package lz4block

import (
	"encoding/binary"
	"math"

	"github.com/pierrec/lz4/v4/internal/lz4errors"
)

// hcDict holds a dictionary and the HC tables with its positions inserted,
// copied into the working tables for each block.
type hcDict struct {
	dict   []byte //lean:reads
	tables hcTables[int32]
	buf    []byte // the dictionary followed by the block being compressed
}

// initDict indexes dict, which has 1 to winSize bytes, unless it is the
// dictionary already indexed.
//
//lean:requires readyHC(c) && readyDictHC(c) && 0 < len(dict) && len(dict) <= 65536
//lean:ensures readyHC(c) && readyDictHC(c) && holdsDictHC(c, dict)
func (c *CompressorHC) initDict(dict []byte) {
	if c.dict == nil {
		c.dict = new(hcDict)
	} else if len(c.dict.dict) == len(dict) && &c.dict.dict[0] == &dict[0] {
		return
	}
	d := c.dict
	d.dict = dict
	// Insert every position, like LZ4_loadDictHC. The chain entries of
	// later positions are written when they are inserted.
	t := &d.tables
	t.hashTable = [htSize]int32{}
	//lean:invariant 0 <= j && (j == 0 || j+3 <= len(dict)) && readyHC(c) && indexing(c, dict, j)
	//lean:decreases len(dict) - j
	for j := 0; j+minMatch <= len(dict); j++ {
		h := blockHashHC(binary.LittleEndian.Uint32(dict[j:]))
		t.chainTable[j&winMask] = t.hashTable[h]
		t.hashTable[h] = int32(j)
	}
}

// CompressBlockWithDict is like CompressBlock, but matches may also refer to
// the last 64 KiB of dict, as for UncompressBlock with the same dict.
// Calling it again with the same dict slice reuses the dictionary's index.
//
//lean:requires readyHC(c) && readyDictHC(c) && len(src) < 281474976710656 && len(dst) < 281474976710656
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && same(dict, old(dict)) && readyHC(c) && readyDictHC(c)
//lean:ensures result0 >= 0 && (result1 != nil ==> result0 == 0)
//lean:ensures result1 == nil && result0 > 0 ==> blockWith(dst, src, old(dict), result0)
//lean:ensures result1 == nil && result0 <= 0 ==> short(dst, src)
//lean:ensures result1 != nil ==> short(dst, src) || len(src) > 2147483647-65536
func (c *CompressorHC) CompressBlockWithDict(src, dst, dict []byte, depth CompressionLevel) (int, error) {
	if len(dict) == 0 {
		return c.CompressBlock(src, dst, depth)
	}
	if len(dict) > winSize {
		dict = dict[len(dict)-winSize:]
	}
	c.initDict(dict)
	if int64(len(src)) > math.MaxInt32-winSize {
		return 0, lz4errors.ErrInvalidSourceShortBuffer
	}
	if c.large == nil {
		c.large = new(hcTables[int32])
	}
	// The primed tables replace the reset that CompressBlock does.
	*c.large = c.dict.tables
	c.largeDirty = true
	d := c.dict
	d.buf = d.buf[:0]
	d.buf = append(d.buf, dict...)
	d.buf = append(d.buf, src...)
	c.large.start = len(dict)
	n, err := compressBlockHC(c.large, d.buf, dst, depth)
	if len(d.buf) > 2*winSize {
		// Keep it only for 64 KiB blocks: a Writer with concurrency keeps a
		// DictCompressor per goroutine, which would otherwise each hold a
		// block of up to 4 MiB.
		d.buf = nil
	}
	return n, err
}

// DictCompressor compresses blocks with a dictionary at Fast or HC levels,
// keeping each level's index of the dictionary.
type DictCompressor struct {
	fast Compressor
	hc   *CompressorHC // allocated on first use
}

// CompressBlock compresses src with dict at level, which must not be
// CCompatFast.
//
//lean:requires len(dst)+len(src) < space && readyBoth(c)
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && same(dict, old(dict)) && readyBoth(c)
//lean:ensures result0 >= 0 && (result1 != nil ==> result0 == 0)
//lean:ensures result1 == nil && result0 > 0 ==> blockWith(dst, src, old(dict), result0)
//lean:ensures result1 == nil && result0 <= 0 ==> short(dst, src)
//lean:ensures result1 != nil ==> short(dst, src) || level != Fast && len(src) > 2147483647-65536
func (c *DictCompressor) CompressBlock(src, dst, dict []byte, level CompressionLevel) (int, error) {
	if level == Fast {
		return c.fast.CompressBlockWithDict(src, dst, dict)
	}
	if c.hc == nil {
		c.hc = new(CompressorHC)
	}
	return c.hc.CompressBlockWithDict(src, dst, dict, level)
}
