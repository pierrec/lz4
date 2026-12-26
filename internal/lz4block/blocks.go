// Package lz4block provides LZ4 BlockSize types and pools of buffers.
package lz4block

import (
	"fmt"
	"sync"
)

const (
	Block64Kb uint32 = 1 << (16 + iota*2)
	Block256Kb
	Block1Mb
	Block4Mb
	Block8Mb = 2 * Block4Mb

	// legacyBlockBound is CompressBlockBound(Block8Mb): legacy frames have
	// no uncompressed blocks, so a compressed block may be larger than 8MB.
	legacyBlockBound = Block8Mb + Block8Mb/255 + 16

	// These hold a window and some linked blocks after it.
	linked64Kb  = winSize + 4*Block64Kb
	linked256Kb = winSize + 4*Block256Kb
)

var (
	blockPool64K  = sync.Pool{New: func() any { return &[Block64Kb]byte{} }}
	blockPool256K = sync.Pool{New: func() any { return &[Block256Kb]byte{} }}
	blockPool1M   = sync.Pool{New: func() any { return &[Block1Mb]byte{} }}
	blockPool4M   = sync.Pool{New: func() any { return &[Block4Mb]byte{} }}
	blockPool8M   = sync.Pool{New: func() any { return &[Block8Mb]byte{} }}

	blockPoolLegacy = sync.Pool{New: func() any { return &[legacyBlockBound]byte{} }}

	blockPoolLinked64K  = sync.Pool{New: func() any { return &[linked64Kb]byte{} }}
	blockPoolLinked256K = sync.Pool{New: func() any { return &[linked256Kb]byte{} }}
)

func Index(b uint32) BlockSizeIndex {
	switch b {
	case Block64Kb:
		return 4
	case Block256Kb:
		return 5
	case Block1Mb:
		return 6
	case Block4Mb:
		return 7
	case Block8Mb: // only valid in legacy mode
		return 3
	}
	return 0
}

func IsValid(b uint32) bool {
	return Index(b) > 0
}

type BlockSizeIndex uint8

func (b BlockSizeIndex) IsValid() bool {
	switch b {
	case 4, 5, 6, 7:
		return true
	}
	return false
}

// Size returns the block size of a valid index, or of Block8Mb's.
func (b BlockSizeIndex) Size() int {
	if b == 3 {
		return int(Block8Mb)
	}
	return 1 << (8 + 2*b)
}

func (b BlockSizeIndex) Get() []byte {
	switch b {
	case 4:
		return blockPool64K.Get().(*[Block64Kb]byte)[:]
	case 5:
		return blockPool256K.Get().(*[Block256Kb]byte)[:]
	case 6:
		return blockPool1M.Get().(*[Block1Mb]byte)[:]
	case 7:
		return blockPool4M.Get().(*[Block4Mb]byte)[:]
	case 3:
		return blockPool8M.Get().(*[Block8Mb]byte)[:]
	default:
		panic(fmt.Errorf("invalid block index %d", b))
	}
}

// GetFor returns a buffer for the first n bytes of a block of size b, which may
// be one for smaller blocks.
func (b BlockSizeIndex) GetFor(n int) []byte {
	for s := BlockSizeIndex(4); s < b; s++ {
		if n <= s.Size() {
			return s.Get()
		}
	}
	return b.Get()
}

// HasLinked reports whether GetLinked has buffers for blocks of size b. Larger
// ones gain little from it.
func (b BlockSizeIndex) HasLinked() bool { return b == 4 || b == 5 }

// GetLinked returns a buffer to decode linked blocks into, one after another,
// so that each has the window right before it.
func (b BlockSizeIndex) GetLinked() []byte {
	switch b {
	case 4:
		return blockPoolLinked64K.Get().(*[linked64Kb]byte)[:]
	case 5:
		return blockPoolLinked256K.Get().(*[linked256Kb]byte)[:]
	default:
		panic(fmt.Errorf("invalid block index %d for linked blocks", b))
	}
}

// GetLegacy returns a buffer for one compressed legacy block.
func GetLegacy() []byte {
	return blockPoolLegacy.Get().(*[legacyBlockBound]byte)[:]
}

func Put(buf []byte) {
	// Safeguard: do not allow invalid buffers.
	switch c := cap(buf); uint32(c) {
	case Block64Kb:
		blockPool64K.Put((*[Block64Kb]byte)(buf[:c]))
	case Block256Kb:
		blockPool256K.Put((*[Block256Kb]byte)(buf[:c]))
	case Block1Mb:
		blockPool1M.Put((*[Block1Mb]byte)(buf[:c]))
	case Block4Mb:
		blockPool4M.Put((*[Block4Mb]byte)(buf[:c]))
	case Block8Mb:
		blockPool8M.Put((*[Block8Mb]byte)(buf[:c]))
	case linked64Kb:
		blockPoolLinked64K.Put((*[linked64Kb]byte)(buf[:c]))
	case linked256Kb:
		blockPoolLinked256K.Put((*[linked256Kb]byte)(buf[:c]))
	case legacyBlockBound:
		blockPoolLegacy.Put((*[legacyBlockBound]byte)(buf[:c]))
	case 0:
		// Allow "returning" an empty buffer.
	default:
		panic(fmt.Errorf("invalid block size %d", c))
	}
}

type CompressionLevel uint32

const (
	Fast CompressionLevel = 0
	// CCompatFast selects CompressorCCompat. The HC levels are powers of two from
	// 1<<9, so it cannot be mistaken for one.
	CCompatFast CompressionLevel = 1
	// CCompatLevel2 to CCompatLevel12 select CompressorCCompatHC at the C
	// library's levels of the same numbers.
	CCompatLevel2  CompressionLevel = 2
	CCompatLevel12 CompressionLevel = 12
)

// IsCCompatHC reports whether l selects CompressorCCompatHC.
func (l CompressionLevel) IsCCompatHC() bool { return l >= CCompatLevel2 && l <= CCompatLevel12 }
