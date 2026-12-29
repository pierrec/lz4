package lz4

import (
	"bytes"
	"fmt"
	"io"
	"math"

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
	buf        lz4stream.Buffer      // what the last block is in, or its window
	end, left  int                   // where that block ends in buf.Data, and how much before it is unread
	reads      chan lz4stream.Buffer // pending data
	handler    func(int)
	cum        uint32
	dictID     uint32 // from DictionaryIDOption, or 0
	dict       []byte // what the next linked block can refer to; see slideWindow
	presetDict []byte // at most winSize bytes, never modified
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

// Size returns the size of the current frame's uncompressed data, if set in the
// stream, or 0 if it is not or does not fit in an int. It is only what the
// stream says until all of the frame has been read, so limit it before you
// allocate that much for data that you do not trust.
func (r *Reader) Size() int {
	switch r.state.state {
	case readState, closedState:
		if n := r.frame.Descriptor.ContentSize; r.frame.Descriptor.Flags.Size() && n <= math.MaxInt {
			return int(n)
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
	r.cum = 0
	switch {
	case r.frameNum > 1:
	case linked && size.HasLinked():
		// The window starts as a copy of the preset dictionary: reading
		// linked blocks overwrites it.
		r.buf.Data = size.GetLinked()
		r.end = copy(r.buf.Data, r.presetDict)
	default:
		r.dict = append(r.dict[:0], r.presetDict...)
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
		if r.left == 0 {
		read:
			if r.isNotConcurrent() {
				n, err = r.read(buf)
			} else {
				r.release()
				var ok bool
				r.buf, ok = <-r.reads
				r.end, r.left = len(r.buf.Data), len(r.buf.Data)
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
			n = copy(buf, r.unread())
			r.left -= n
		}
		r.handler(n)
	}
	return
}

// read uncompresses the next block as follows:
//   - if buf has enough room, the block is uncompressed into it directly
//     and the length of used space is returned
//   - else, the uncompressed data is what r.unread returns, and 0 is returned
func (r *Reader) read(buf []byte) (int, error) {
	block := r.frame.Blocks.Block
	_, err := block.Read(r.frame, r.src, r.cum)
	if err != nil {
		return 0, err
	}
	linked := !r.frame.Descriptor.Flags.BlockIndependence()
	if linked && r.frame.BlockSizeIndex().HasLinked() {
		return r.readLinked(buf)
	}
	size := block.MaxLen(r.frame)
	direct := len(buf) >= size
	var dst []byte
	if direct {
		// Decompress directly into buf.
		// No more than a block, so that a block that decompresses to
		// more than the frame's block size is rejected as it is otherwise.
		dst = buf[:size]
	} else {
		if size > cap(r.buf.Data) {
			r.buf.Release()
			r.buf.Data = r.frame.BlockSizeIndex().GetFor(size)
		}
		dst = r.buf.Data[:cap(r.buf.Data)]
	}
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
		return len(dst), nil
	}
	r.end, r.left = len(dst), len(dst)
	return 0, nil
}

// readLinked is read for linked blocks of a size that GetLinked has buffers
// for. Each is decoded right after its window, where matches in the window are
// as fast as those in the block.
func (r *Reader) readLinked(buf []byte) (int, error) {
	block := r.frame.Blocks.Block
	size := r.frame.BlockSizeIndex().Size()
	out := r.buf.Data
	window := out[max(0, r.end-winSize):r.end]
	if len(buf) >= size && size > winSize {
		// Straight into buf, then copy only the next window.
		dst, err := block.Uncompress(r.frame, buf[:size], window, true)
		if err != nil {
			return 0, err
		}
		tail := dst[max(0, len(dst)-winSize):]
		if len(tail) == winSize {
			r.end = 0
		} else if r.end+len(tail) > len(out) {
			r.end = copy(out, window)
		}
		r.end += copy(out[r.end:], tail)
		return len(dst), nil
	}
	if r.end+size > len(out) {
		r.end = copy(out, window)
		window = out[:r.end]
	}
	dst, err := block.Uncompress(r.frame, out[r.end:r.end+size], window, true)
	if err != nil {
		return 0, err
	}
	r.end += len(dst)
	r.left = len(dst)
	return 0, nil
}

// unread returns what is left to read of the last block.
func (r *Reader) unread() []byte { return r.buf.Data[r.end-r.left : r.end] }

// release returns the buffer that the last block is in.
func (r *Reader) release() {
	if r.buf.Data != nil {
		r.buf.Release()
		r.buf = lz4stream.Buffer{}
	}
	r.end, r.left = 0, 0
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

	if r.left > 0 {
		// A previous Read left part of the current block unconsumed.
		var bn int
		bn, err = lz4stream.WriteAll(w, r.unread())
		n += int64(bn)
		r.left = 0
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
			_, err = r.read(nil)
			dst.Data = r.unread()
			bn = r.left
			r.left = 0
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
