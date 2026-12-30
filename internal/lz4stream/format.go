package lz4stream

import (
	"encoding/binary"
	"fmt"

	"github.com/pierrec/lz4/v4/internal/lz4block"
	"github.com/pierrec/lz4/v4/internal/lz4errors"
	"github.com/pierrec/lz4/v4/internal/xxh32"
)

// next is what comes next in a file.
type next uint8

const (
	atMagic      next = iota
	atSkip            // the size of a skippable frame, and as many bytes
	atDescriptor      // for descriptor
	atBlock           // the size of a block or the end mark, for block
	atPeek            // more of a legacy block, or the end of a kernel image, for peek
	atData            // length bytes, and the block's checksum if it has one
	atEnd             // the frame's checksum if it has one, for end
)

// parser says what the bytes of a file are. It does no I/O: the Frame reads
// what comes next, and passes it to the method for it.
//
// go2lean translates the functions marked //lean: here, and
// proofs/Lz4/Go/Reader.lean proves what files they accept.
type parser struct {
	Descriptor FrameDescriptor
	next       next
	legacy     bool
	most       int           // bytes in a block
	word       DataBlockSize // of the block
	length     int           // of the block
	size       uint64        // uncompressed bytes of the frame so far
}

// mayEnd reports whether a file can end here.
//
//lean:ensures true
func (p *parser) mayEnd() bool {
	// Legacy frames have no end mark.
	return p.next == atMagic || p.legacy && (p.next == atBlock || p.next == atPeek)
}

//lean:ensures true
func (p *parser) magic(x uint32) error {
	switch {
	case x == frameMagic:
		p.next = atDescriptor
	case x == frameMagicLegacy:
		p.next = atBlock
		p.legacy = true
		p.most = lz4block.CompressBlockBound(int(lz4block.Block8Mb))
		p.size = 0
		p.Descriptor.flags = 0
	case x>>4 == frameSkipMagic>>4: // all 16 values are valid
		p.next = atSkip
	default:
		return lz4errors.ErrInvalidFrame
	}
	return nil
}

//lean:ensures true
func (p *parser) skipped() { p.next = atMagic }

// descriptorLen is the length of a descriptor with these flags.
//
//lean:ensures true
func (x DescriptorFlags) descriptorLen() int {
	n := 3
	if x.Size() {
		n += 8
	}
	if x.DictID() {
		n += 4
	}
	return n
}

// descriptor takes the descriptorLen bytes of a descriptor.
//
//lean:ensures true
func (p *parser) descriptor(b []byte) error {
	p.legacy = false // only now, as magic may have ended a legacy frame
	p.size = 0
	fd := &p.Descriptor
	fd.flags = DescriptorFlags(binary.LittleEndian.Uint16(b))
	if fd.flags.Size() {
		fd.contentSize = binary.LittleEndian.Uint64(b[2:])
	}
	n := len(b) - 1
	fd.checksum = b[n]
	if c := descriptorChecksum(b[:n]); fd.checksum != c {
		return fmt.Errorf("%w: got %x; expected %x", lz4errors.ErrInvalidHeaderChecksum, c, fd.checksum)
	}
	if v := fd.flags.Version(); v != 1 {
		return fmt.Errorf("%w: version %d", lz4errors.ErrInvalidFrameDescriptor, v)
	}
	if fd.flags&descriptorReserved != 0 {
		return fmt.Errorf("%w: reserved bits %#04x set", lz4errors.ErrInvalidFrameDescriptor, uint16(fd.flags&descriptorReserved))
	}
	fd.dictID = 0
	if fd.flags.DictID() {
		fd.dictID = binary.LittleEndian.Uint32(b[n-4:])
	}
	size := fd.flags.BlockSizeIndex()
	if !size.IsValid() {
		return lz4errors.ErrOptionInvalidBlockSize
	}
	p.most = size.Size()
	p.next = atBlock
	return nil
}

//lean:ensures true
func (p *parser) block(x uint32) error {
	switch {
	case !p.legacy:
		if x == 0 {
			p.next = atEnd
			return nil
		}
	case x == frameMagicLegacy:
		return nil // the same frame goes on
	case x == uint32(p.size):
		// The Linux kernel appends the size of the image, which may also be
		// that of a block. A block has data after it.
		p.next = atPeek
		return nil
	case x == frameMagic || x>>4 == frameSkipMagic>>4:
		return p.magic(x)
	}
	return p.data(x)
}

// peek takes whether there is more after a size that may be a kernel image's.
//
//lean:ensures true
func (p *parser) peek(more bool) error {
	if !more {
		p.next = atMagic
		return nil
	}
	x := uint32(p.size)
	if DataBlockSize(x).size() == 0 {
		return lz4errors.ErrOptionInvalidBlockSize
	}
	return p.data(x)
}

func (p *parser) data(x uint32) error {
	p.word = DataBlockSize(x)
	p.length = p.word.size()
	if p.length > p.most {
		return lz4errors.ErrOptionInvalidBlockSize
	}
	p.next = atData
	return nil
}

//lean:ensures true
func (p *parser) dataRead() { p.next = atBlock }

// end takes the checksum that the frame ends with, and that of its output. Both
// are 0 if the frame has none.
//
//lean:ensures true
func (p *parser) end(want, got uint32) error {
	if want != got {
		return fmt.Errorf("%w: got %x; expected %x", lz4errors.ErrInvalidFrameChecksum, got, want)
	}
	// A declared size of 0 means unknown, as in the C library: releases up to
	// v4.1.30 wrote it for data of any size after SizeOption and Reset.
	if fd := &p.Descriptor; fd.flags.Size() && fd.contentSize != 0 && p.size != fd.contentSize {
		return fmt.Errorf("%w: got %d; expected %d", lz4errors.ErrInvalidContentSize, p.size, fd.contentSize)
	}
	p.next = atMagic
	return nil
}

// header writes the start of a frame to b, and returns its length.
//
//lean:ensures true
func (fd *FrameDescriptor) header(b []byte, legacy bool) int {
	if legacy {
		binary.LittleEndian.PutUint32(b, frameMagicLegacy)
		return 4
	}
	binary.LittleEndian.PutUint32(b, frameMagic)
	binary.LittleEndian.PutUint16(b[4:], uint16(fd.flags))
	n := 6
	if fd.flags.Size() {
		binary.LittleEndian.PutUint64(b[n:], fd.contentSize)
		n += 8
	}
	if fd.flags.DictID() {
		binary.LittleEndian.PutUint32(b[n:], fd.dictID)
		n += 4
	}
	fd.checksum = descriptorChecksum(b[4:n])
	b[n] = fd.checksum
	return n + 1
}

func descriptorChecksum(buf []byte) byte {
	return byte(xxh32.ChecksumZero(buf) >> 8)
}
