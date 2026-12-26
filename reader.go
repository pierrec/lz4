package lz4

import (
	"bytes"
	"fmt"
	"io"

	"github.com/pierrec/lz4/v4/internal/lz4errors"
	"github.com/pierrec/lz4/v4/internal/lz4stream"
)

var readerStates = []aState{
	noState:     newState,
	errorState:  newState,
	newState:    readState,
	readState:   closedState,
	closedState: newState,
}

// NewReader returns a new LZ4 frame decoder.
func NewReader(r io.Reader) *Reader {
	return newReader(r, false)
}

func newReader(r io.Reader, legacy bool) *Reader {
	zr := &Reader{frame: lz4stream.NewFrame()}
	zr.state.init(readerStates)
	_ = zr.Apply(DefaultConcurrency, defaultOnBlockDone)
	zr.Reset(r)
	return zr
}

// Reader allows reading an LZ4 stream.
type Reader struct {
	state      _State
	src        io.Reader             // source reader
	num        int                   // concurrency level
	frameNum   int                   // num for the current frame: 1 if its blocks are linked, and large
	frame      *lz4stream.Frame      // frame being read
	data       []byte                // the current block
	buf        lz4stream.Buffer      // that data is in
	reads      chan lz4stream.Buffer // pending data
	idx        int                   // size of pending data
	handler    func(int)
	cum        uint32
	dict       []byte // what the next linked block can refer to; see slideWindow
	linked     []byte // if not nil, linked blocks are decoded into it; see readLinked
	end        int    // where the last one ends in linked
	presetDict []byte // at most winSize bytes, never modified
	dictID     uint32 // from DictionaryIDOption, or 0
}

func (*Reader) private() {}

func (r *Reader) Apply(options ...Option) (err error) {
	defer r.state.check(&err)
	switch r.state.state {
	case newState:
	case errorState:
		return r.state.err
	default:
		return lz4errors.ErrOptionClosedOrError
	}
	for _, o := range options {
		if err = o(r); err != nil {
			return
		}
	}
	return
}

// Size returns the size of the current frame's uncompressed data, if set in the stream.
func (r *Reader) Size() int {
	switch r.state.state {
	case readState, closedState:
		if r.frame.Descriptor.Flags.Size() {
			return int(r.frame.Descriptor.ContentSize)
		}
	}
	return 0
}

func (r *Reader) isNotConcurrent() bool {
	return r.frameNum == 1
}

func (r *Reader) init() error {
	err := r.frame.ParseHeaders(r.src)
	if err != nil {
		return err
	}
	if fd := &r.frame.Descriptor; fd.Flags.DictID() {
		// Decoding without the right dictionary would produce garbage.
		if len(r.presetDict) == 0 {
			return fmt.Errorf("%w: dictionary ID %#x without a dictionary", lz4errors.ErrInvalidFrameDescriptor, fd.DictID)
		}
		if r.dictID != 0 && fd.DictID != r.dictID {
			return fmt.Errorf("%w: dictionary ID %#x; expected %#x", lz4errors.ErrInvalidFrameDescriptor, fd.DictID, r.dictID)
		}
	}
	r.frameNum = r.num
	size := r.frame.BlockSizeIndex()
	linked := !r.frame.Descriptor.Flags.BlockIndependence()
	if linked && !size.HasLinked() {
		// We can't decompress dependent blocks concurrently, and it is not
		// always faster to checksum and use large ones at the same time.
		// Instead of throwing an error to the user, silently drop concurrency
		// for this frame.
		r.frameNum = 1
	}
	data, err := r.frame.InitR(r.src, r.frameNum, r.presetDict)
	if err != nil {
		return err
	}
	r.reads = data
	r.idx = 0
	r.cum = 0
	switch {
	case r.frameNum > 1:
	case linked && size.HasLinked():
		// The window starts as a copy of the preset dictionary: reading
		// linked blocks overwrites it.
		r.linked = size.GetLinked()
		r.buf.Data = r.linked
		r.end = copy(r.linked, r.presetDict)
	default:
		r.dict = append(r.dict[:0], r.presetDict...)
		r.data = size.Get()
		r.buf.Data = r.data
	}
	return nil
}

// Read reads uncompressed data into buf. It returns the data of at most one
// block, rather than wait for more to fill buf, so that a peer's Writer.Flush
// makes what it wrote available. Use io.ReadFull to fill buf.
func (r *Reader) Read(buf []byte) (n int, err error) {
	switch r.state.state {
	case readState:
	case closedState:
		return 0, io.EOF
	case errorState:
		return 0, r.state.err
	case newState:
		// First initialization.
		if err = r.init(); r.state.next(err) {
			return
		}
	default:
		return 0, r.state.fail()
	}
	defer r.state.check(&err)
	for n == 0 && len(buf) > 0 { // skip empty blocks
		if r.idx == 0 {
		read:
			if r.isNotConcurrent() {
				n, err = r.read(buf)
			} else {
				r.release()
				var ok bool
				r.buf, ok = <-r.reads
				r.data = r.buf.Data
				if !ok {
					// The read loop has exited: something went wrong or we are done.
					// An empty block is not a signal, as it may precede an error.
					err = r.frame.Blocks.ErrorR()
				}
			}
			switch err {
			case nil:
			case lz4errors.ErrEndOfStream:

				// Read Checksum.
				err = r.frame.CloseR(r.src)
				if err != nil {
					return
				}

				// Check for a new stream, keeping its magic number if a
				// legacy frame read it.
				next := r.frame.Next
				r.Reset(r.src)
				r.frame.Next = next
				if err = r.init(); r.state.next(err) {
					return
				}

				goto read
			case io.EOF:
				if er := r.frame.CloseR(r.src); er != nil {
					err = er
				}
				r.release()
				// reset frame to release the buffer held by Block
				r.frame.Reset(r.frameNum)
				return
			default:
				return
			}
		}
		if n == 0 {
			// Fill buf with buffered data.
			n = copy(buf, r.data[r.idx:])
			r.idx += n
			if r.idx == len(r.data) {
				// All data read, get ready for the next Read.
				r.idx = 0
			}
		}
		r.handler(n)
	}
	return
}

// read uncompresses the next block as follows:
//   - if buf has enough room, the block is uncompressed into it directly
//     and the length of used space is returned
//   - else, the uncompressed data is stored in r.data and 0 is returned
func (r *Reader) read(buf []byte) (int, error) {
	block := r.frame.Blocks.Block
	_, err := block.Read(r.frame, r.src, r.cum)
	if err != nil {
		return 0, err
	}
	if r.linked != nil {
		return r.readLinked(buf)
	}
	var direct bool
	dst := r.data[:cap(r.data)]
	if len(buf) >= len(dst) {
		// Decompress directly into buf.
		// trim r.data as it is not needed now
		r.data = r.data[:0]
		direct = true
		// No more than a block, so that a block that decompresses to
		// more than the frame's block size is rejected as it is otherwise.
		dst = buf[:len(dst)]
	}
	linked := !r.frame.Descriptor.Flags.BlockIndependence()
	dict := r.presetDict
	if linked {
		dict = r.dict
	}
	dst, err = block.Uncompress(r.frame, dst, dict, true)
	if err != nil {
		return 0, err
	}
	if linked {
		r.dict = slideWindow(r.dict, dst)
	}
	r.cum += uint32(len(dst))
	if direct {
		r.data = r.data[:0]
		return len(dst), nil
	}
	r.data = dst
	return 0, nil
}

// readLinked is read for blocks in r.linked. Each is decoded right after its
// window, where matches in the window are as fast as those in the block.
func (r *Reader) readLinked(buf []byte) (int, error) {
	block := r.frame.Blocks.Block
	size := r.frame.BlockSizeIndex().Size()
	window := r.linked[max(0, r.end-winSize):r.end]
	if len(buf) >= size && size > winSize {
		// Straight into buf, then copy only the next window.
		dst, err := block.Uncompress(r.frame, buf[:size], window, true)
		if err != nil {
			return 0, err
		}
		r.data = nil
		tail := dst[max(0, len(dst)-winSize):]
		if len(tail) == winSize {
			r.end = 0
		} else if r.end+len(tail) > len(r.linked) {
			r.end = copy(r.linked, window)
		}
		r.end += copy(r.linked[r.end:], tail)
		return len(dst), nil
	}
	if r.end+size > len(r.linked) {
		r.end = copy(r.linked, window)
		window = r.linked[:r.end]
	}
	dst, err := block.Uncompress(r.frame, r.linked[r.end:r.end+size], window, true)
	if err != nil {
		return 0, err
	}
	r.data = dst
	r.end += len(dst)
	return 0, nil
}

// release returns the buffer that r.data is in.
func (r *Reader) release() {
	r.buf.Release()
	r.buf = lz4stream.Buffer{}
	r.data, r.linked = nil, nil
}

// winSize is how far back a match can reach, so how much of the output a
// linked block can refer to.
const winSize = 64 << 10

// slideWindow appends block to window, keeping at least its last winSize
// bytes. It moves them to the front once window holds 2*winSize, so that
// window stops growing and a block copies at most winSize bytes.
func slideWindow(window, block []byte) []byte {
	if len(block) >= winSize {
		return append(window[:0], block[len(block)-winSize:]...)
	}
	if len(window)+len(block) > 2*winSize {
		keep := winSize - len(block)
		window = window[:copy(window, window[len(window)-keep:])]
	}
	return append(window, block...)
}

// Reset clears the state of the Reader r such that it is equivalent to its
// initial state from NewReader, but instead reading from reader.
// No access to reader is performed.
// With concurrency, Reset waits for a read of the previous source that is in
// progress to return; the previous source is then no longer used. A concurrent
// Reader that is dropped before the end of its stream needs a Reset to free its
// go routines and buffers; reader may be nil for that.
func (r *Reader) Reset(reader io.Reader) {
	r.release()
	r.frame.Reset(r.frameNum)
	r.state.reset()
	r.src = reader
	r.reads = nil
}

// WriteTo efficiently uncompresses the data from the Reader underlying source to w.
func (r *Reader) WriteTo(w io.Writer) (n int64, err error) {
	switch r.state.state {
	case readState:
	case closedState, errorState:
		if r.state.err == io.EOF {
			// Read reached the end of the stream, which WriteTo does not
			// report as an error.
			return 0, nil
		}
		return 0, r.state.err
	case newState:
		if err = r.init(); r.state.next(err) {
			if err == io.EOF {
				// An empty source is an empty stream; WriteTo reports
				// success rather than io.EOF.
				err = nil
			}
			return
		}
	default:
		return 0, r.state.fail()
	}
	defer r.state.nextd(&err)
	defer func() {
		if err != nil {
			// Don't leave a concurrent read-ahead using the source, as
			// after a failed write to w.
			r.frame.Blocks.StopR()
		}
	}()

	if r.idx > 0 {
		// A previous Read left part of the current block unconsumed.
		var bn int
		bn, err = lz4stream.WriteAll(w, r.data[r.idx:])
		n += int64(bn)
		r.idx = 0
		if err != nil {
			return
		}
		r.handler(bn)
	}

	for {
		var bn int
		var dst lz4stream.Buffer
	read:
		if r.isNotConcurrent() {
			// Uncompress into r.data, which init sizes for every frame.
			_, err = r.read(nil)
			dst.Data = r.data
			bn = len(r.data)
		} else {
			var ok bool
			dst, ok = <-r.reads
			bn = len(dst.Data)
			if !ok {
				// The read loop has exited: something went wrong or we are done.
				err = r.frame.Blocks.ErrorR()
			}
		}
		switch err {
		case nil:
		case lz4errors.ErrEndOfStream:
			// Read Checksum.
			err = r.frame.CloseR(r.src)
			if err != nil {
				return
			}
			// Check for a new stream, as in Read.
			next := r.frame.Next
			r.Reset(r.src)
			r.frame.Next = next
			if err = r.init(); r.state.next(err) {
				if err == io.EOF {
					err = nil
				}
				return
			}
			goto read
		case io.EOF:
			err = r.frame.CloseR(r.src)
			return
		default:
			return
		}
		r.handler(bn)
		bn, err = lz4stream.WriteAll(w, dst.Data)
		if !r.isNotConcurrent() {
			dst.Release()
		}
		n += int64(bn)
		if err != nil {
			return
		}
	}
}

// ValidFrameHeader returns a bool indicating if the given bytes slice matches a LZ4 header.
func ValidFrameHeader(in []byte) (bool, error) {
	f := lz4stream.NewFrame()
	err := f.ParseHeaders(bytes.NewReader(in))
	if err == nil {
		return true, nil
	}
	if err == lz4errors.ErrInvalidFrame {
		return false, nil
	}
	return false, err
}
