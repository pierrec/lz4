// Package lz4stream provides the types that support reading and writing LZ4 data streams.
package lz4stream

import (
	"encoding/binary"
	"fmt"
	"io"

	"github.com/pierrec/lz4/v4/internal/lz4block"
	"github.com/pierrec/lz4/v4/internal/lz4errors"
	"github.com/pierrec/lz4/v4/internal/xxh32"
)

//go:generate go run gen.go

const (
	frameMagic       uint32 = 0x184D2204
	frameSkipMagic   uint32 = 0x184D2A50
	frameMagicLegacy uint32 = 0x184C2102
)

func NewFrame() *Frame {
	return &Frame{}
}

type Frame struct {
	buf      [19]byte // the magic number and frame descriptor take at most 4+2(flags)+8(size)+4(dict id)+1(checksum)=19 bytes
	parser            // of the bytes read; a Writer uses its Descriptor and size
	Blocks   Blocks
	checksum xxh32.XXHZero
}

// unexpectedEOF is for reads that must not hit the end of the source,
// because the frame is not complete yet.
func unexpectedEOF(err error) error {
	if err == io.EOF {
		return io.ErrUnexpectedEOF
	}
	return err
}

// Reset allows reusing the Frame.
// The Descriptor configuration is not modified.
func (f *Frame) Reset(num int) {
	f.NextFrame(num)
	f.next = atMagic
	f.legacy = false
	// contentSize is kept: it is a Writer option, and readers only use it
	// when the descriptor they parsed has the size flag.
	f.Descriptor.checksum = 0
}

// NextFrame is Reset for a reader that goes on with the same source.
func (f *Frame) NextFrame(num int) {
	_ = f.Blocks.close(f, num) // waits for goroutines that use the frame
}

func (f *Frame) InitW(dst io.Writer, num int, legacy bool) {
	f.legacy = legacy
	if !legacy {
		f.Descriptor.initW()
	}
	f.Blocks.initW(f, dst, num)
	f.checksum.Reset()
	f.size = 0
}

func (f *Frame) CloseW(dst io.Writer, num int) error {
	if err := f.Blocks.close(f, num); err != nil {
		return err
	}
	if f.isLegacy() {
		return nil
	}
	if f.Descriptor.flags.Size() && f.size != f.Descriptor.contentSize {
		// Leave the frame without its end mark: it is invalid anyway.
		return fmt.Errorf("%w: wrote %d; expected %d", lz4errors.ErrInvalidContentSize, f.size, f.Descriptor.contentSize)
	}
	buf := f.buf[:0]
	// End mark (data block size of uint32(0)).
	buf = append(buf, 0, 0, 0, 0)
	if f.Descriptor.flags.ContentChecksum() {
		buf = f.checksum.Sum(buf)
	}
	_, err := WriteAll(dst, buf)
	return err
}

func (f *Frame) isLegacy() bool {
	return f.legacy
}

// BlockSizeIndex returns the block size of the frame; legacy frames
// have no descriptors and return 8Mb.
func (f *Frame) BlockSizeIndex() lz4block.BlockSizeIndex {
	if f.isLegacy() {
		return lz4block.Index(lz4block.Block8Mb)
	}
	return f.Descriptor.flags.BlockSizeIndex()
}

// ParseHeaders reads up to the first block of the next frame.
func (f *Frame) ParseHeaders(src io.Reader) error {
	for {
		switch f.next {
		case atMagic:
			x, err := f.readUint32(src)
			if err != nil {
				return err
			}
			if err := f.magic(x); err != nil {
				return err
			}
		case atSkip:
			skip, err := f.readUint32(src)
			if err != nil {
				return err
			}
			if _, err := io.CopyN(io.Discard, src, int64(skip)); err != nil {
				return unexpectedEOF(err)
			}
			f.skipped()
		case atDescriptor:
			// The flags and the checksum, if there are no optional fields.
			buf := f.buf[:3]
			if _, err := io.ReadFull(src, buf); err != nil {
				return unexpectedEOF(err)
			}
			if n := DescriptorFlags(binary.LittleEndian.Uint16(buf)).descriptorLen(); n > 3 {
				buf = f.buf[:n]
				if _, err := io.ReadFull(src, buf[3:]); err != nil {
					return unexpectedEOF(err)
				}
			}
			if err := f.descriptor(buf); err != nil {
				return err
			}
		default:
			f.checksum.Reset()
			return nil
		}
	}
}

// readUint32 returns io.EOF only if the file can end here.
func (f *Frame) readUint32(src io.Reader) (uint32, error) {
	if _, err := io.ReadFull(src, f.buf[:4]); err != nil {
		if !f.mayEnd() {
			err = unexpectedEOF(err)
		}
		return 0, err
	}
	return binary.LittleEndian.Uint32(f.buf[:4]), nil
}

// InitR starts reading the frame's blocks. With num > 1, the blocks must be
// independent, or of a size that GetLinked has buffers for. They are decoded
// with dict, which must not change.
func (f *Frame) InitR(src io.Reader, num int, dict []byte) (chan Buffer, error) {
	return f.Blocks.initR(f, num, src, dict)
}

func (f *Frame) CloseR(src io.Reader) (err error) {
	if f.isLegacy() {
		return nil
	}
	if r := f.Blocks.reader; r != nil {
		// The async reader parses, checksums and counts on its own copy of
		// the frame. Its goroutines are done by the time its channel closes,
		// which is before the caller sees end of stream and gets here.
		f.parser, f.checksum = r.frame.parser, r.frame.checksum
	}
	var want, got uint32
	if f.Descriptor.flags.ContentChecksum() {
		if want, err = f.readUint32(src); err != nil {
			return err
		}
		got = f.checksum.Sum32()
	}
	return f.end(want, got)
}

// FrameDescriptor describes a frame. Its fields are not exported, so that other
// packages can change them only with its methods.
type FrameDescriptor struct {
	flags       DescriptorFlags
	contentSize uint64
	dictID      uint32 // read from the descriptor if flags.DictID()
	checksum    uint8
}

// Flags returns a copy of the flags.
func (fd *FrameDescriptor) Flags() DescriptorFlags { return fd.flags }

// ContentSize returns the size of the content, if Flags().Size().
func (fd *FrameDescriptor) ContentSize() uint64 { return fd.contentSize }

// DictID returns the ID of the dictionary, if Flags().DictID().
func (fd *FrameDescriptor) DictID() uint32 { return fd.dictID }

func (fd *FrameDescriptor) initW() {
	fd.flags.VersionSet(1)
	fd.flags.BlockIndependenceSet(true)
}

// SetBlockSize sets the size of the blocks. Only a frame that can be legacy
// can have Block8Mb.
func (fd *FrameDescriptor) SetBlockSize(size uint32, legacy bool) error {
	i := lz4block.Index(size)
	if !i.IsValid() && !(legacy && lz4block.IsValid(size)) {
		return fmt.Errorf("%w: %d", lz4errors.ErrOptionInvalidBlockSize, size)
	}
	fd.flags.BlockSizeIndexSet(i)
	return nil
}

// SetSize sets the size of the content, which 0 leaves out of the header.
func (fd *FrameDescriptor) SetSize(size uint64) {
	fd.flags.SizeSet(size > 0)
	fd.contentSize = size
}

// SetDictID sets the ID of the dictionary, which 0 leaves out of the header.
func (fd *FrameDescriptor) SetDictID(id uint32) {
	fd.flags.DictIDSet(id != 0)
	fd.dictID = id
}

// SetBlockChecksum sets whether each block has a checksum.
func (fd *FrameDescriptor) SetBlockChecksum(v bool) { fd.flags.BlockChecksumSet(v) }

// SetContentChecksum sets whether the frame ends with a checksum of its content.
func (fd *FrameDescriptor) SetContentChecksum(v bool) { fd.flags.ContentChecksumSet(v) }

func (fd *FrameDescriptor) Write(f *Frame, dst io.Writer) error {
	if fd.checksum > 0 {
		// Header already written.
		return nil
	}

	_, err := WriteAll(dst, f.buf[:fd.header(f.buf[:], f.isLegacy())])
	return err
}

// Bits of the FLG (low) and BD (high) descriptor bytes that the format
// reserves, and the dictionary ID flag, which the generated DescriptorFlags
// accessors leave out.
const (
	descriptorReserved DescriptorFlags = 1<<1 | 0xF<<8 | 1<<15
	descriptorDictID   DescriptorFlags = 1 << 0
)

// DictID reports whether the descriptor holds a dictionary ID.
func (x DescriptorFlags) DictID() bool { return x&descriptorDictID != 0 }

// DictIDSet sets whether the descriptor holds a dictionary ID.
func (x *DescriptorFlags) DictIDSet(v bool) {
	*x &^= descriptorDictID
	if v {
		*x |= descriptorDictID
	}
}
