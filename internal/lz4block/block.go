package lz4block

//go:generate go run -C _gen ./encode -arch amd64 -out ../encode.s -arm64-promote-stack-slots -arm64-pair-vector-moves
//go:generate go run -C _gen ./encode -arch arm64 -out ../encode.s -arm64-promote-stack-slots -arm64-pair-vector-moves
//go:generate go run -C _gen ./hc -arch amd64 -out ../hc.s -arm64-promote-stack-slots -arm64-pair-vector-moves
//go:generate go run -C _gen ./hc -arch arm64 -out ../hc.s -arm64-promote-stack-slots -arm64-pair-vector-moves

import (
	"encoding/binary"
	"math"
	"math/bits"
	"sync"

	"github.com/pierrec/lz4/v4/internal/lz4errors"
)

const (
	// The following constants are used to setup the compression algorithm.
	minMatch   = 4  // the minimum size of the match sequence size (4 bytes)
	winSizeLog = 16 // LZ4 64Kb window size limit
	winSize    = 1 << winSizeLog
	winMask    = winSize - 1 // 64Kb window of previous data for dependent blocks

	// hashLog determines the size of the hash table used to quickly find a previous match position.
	// Its value influences the compression speed and memory usage, the lower the faster,
	// but at the expense of the compression ratio.
	// 16 seems to be the best compromise for fast compression.
	hashLog = 16
	htSize  = 1 << hashLog

	mfLimit = 10 + minMatch // The last match cannot start within the last 14 bytes.
)

//lean:requires e != nil
//lean:ensures e != nil && (*e == nil) == (old(*e) == nil && !panicking())
func recoverBlock(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = lz4errors.ErrInvalidSourceShortBuffer
	}
}

// blockHash hashes the lower 6 bytes into a value < htSize.
//
//lean:ensures result < 65536
func blockHash(x uint64) uint32 {
	const prime6bytes = 227718039650203
	return uint32(((x << (64 - 48)) * prime6bytes) >> (64 - hashLog))
}

//lean:requires 0 <= n && n < 281474976710656
//lean:ensures bounded(n, result)
func CompressBlockBound(n int) int {
	return n + n/255 + 16
}

//lean:requires len(dst)+len(src)+len(dict) < space
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && same(dict, old(dict))
//lean:ensures result1 == nil ==> stands(old(src), old(dst), old(dict), dst, result0)
//lean:ensures result1 != nil ==> invalid(old(src), old(dst), old(dict)) && result0 == 0
func UncompressBlock(src, dst, dict []byte) (int, error) {
	if len(src) == 0 {
		return 0, nil
	}
	checkDecode(dst, src, dict)
	if di := decodeBlock(dst, src, dict); di >= 0 {
		return di, nil
	}
	return 0, lz4errors.ErrInvalidSourceShortBuffer
}

type Compressor struct {
	// Offsets are at most 64kiB, so we can store only the lower 16 bits of
	// match positions: effectively, an offset from some 64kiB block boundary.
	//
	// When we retrieve such an offset, we interpret it as relative to the last
	// block boundary si &^ 0xffff, or the one before, (si &^ 0xffff) - 0x10000,
	// depending on which of these is inside the current window. If a table
	// entry was generated more than 64kiB back in the input, we find out by
	// inspecting the input stream.
	table [htSize]uint16

	// Bitmap indicating which positions in the table are in use.
	// This allows us to quickly reset the table for reuse,
	// without having to zero everything.
	inUse [htSize / 32]uint32

	// Dictionary state, used only by CompressBlockWithDict (see block_dict.go).
	dict     []byte //lean:reads
	dictData *dictData
}

// Get returns the position of a presumptive match for the hash h.
// The match may be a false positive due to a hash collision or an old entry.
// If si < winSize, the return value may be negative.
//
//lean:requires ready(c) && 0 <= si && si < space
//lean:ensures result < si && si-65536 <= result
func (c *Compressor) get(h uint32, si int) int {
	h &= htSize - 1
	i := 0
	if c.inUse[h/32]&(1<<(h%32)) != 0 {
		i = int(c.table[h])
	}
	i += si &^ winMask
	if i >= si {
		// Try previous 64kiB block (negative when in first block).
		i -= winSize
	}
	return i
}

//lean:requires ready(c)
//lean:ensures ready(c) && keepsDict(c, old(c))
func (c *Compressor) put(h uint32, si int) {
	h &= htSize - 1
	c.table[h] = uint16(si)
	c.inUse[h/32] |= 1 << (h % 32)
}

//lean:requires ready(c)
//lean:ensures ready(c) && cleared(c) && keepsDict(c, old(c))
func (c *Compressor) reset() { c.inUse = [htSize / 32]uint32{} }

var compressorPool = sync.Pool{New: func() any { return new(Compressor) }}

func CompressBlock(src, dst []byte) (int, error) {
	c := compressorPool.Get().(*Compressor)
	n, err := c.CompressBlock(src, dst)
	compressorPool.Put(c)
	return n, err
}

//lean:requires len(dst)+len(src) < space && ready(c)
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && ready(c) && keepsDict(c, old(c))
//lean:ensures result0 >= 0 && (result1 != nil ==> result0 == 0)
//lean:ensures result1 == nil && result0 > 0 ==> block(dst, src, result0)
//lean:ensures result1 != nil || result0 <= 0 ==> short(dst, src)
func (c *Compressor) CompressBlock(src, dst []byte) (int, error) {
	// Return 0, nil only if the destination buffer size is < CompressBlockBound.
	isNotCompressible := len(dst) < CompressBlockBound(len(src))

	var di, anchor int
	if len(src) > mfLimit {
		// Zero out reused table to avoid non-deterministic output (issue #65).
		c.reset()
		di, anchor = compressBlockCore(dst, src, &c.table, &c.inUse)
		if di < 0 {
			return 0, lz4errors.ErrInvalidSourceShortBuffer
		}
	}

	if isNotCompressible && anchor == 0 {
		// Incompressible.
		return 0, nil
	}

	// Last literals.
	if di >= len(dst) {
		return 0, lz4errors.ErrInvalidSourceShortBuffer
	}
	lLen := len(src) - anchor
	if lLen < 0xF {
		dst[di] = byte(lLen << 4)
	} else {
		dst[di] = 0xF0
		di++
		//lean:invariant len(dst) == len(old(dst)) && same(src, old(src)) && ready(c) && keepsDict(c, old(c)) && run(dst, src, 0, di, anchor, lLen)
		//lean:decreases lLen
		for lLen -= 0xF; lLen >= 0xFF && di < len(dst); lLen -= 0xFF {
			dst[di] = 0xFF
			di++
		}
		if di >= len(dst) {
			return 0, lz4errors.ErrInvalidSourceShortBuffer
		}
		dst[di] = byte(lLen)
	}
	di++

	// Write the last literals.
	if isNotCompressible && di >= anchor {
		// Incompressible.
		return 0, nil
	}
	if di+len(src)-anchor > len(dst) {
		return 0, lz4errors.ErrInvalidSourceShortBuffer
	}
	di += copy(dst[di:di+len(src)-anchor], src[anchor:])
	return di, nil
}

// compressBlockCoreGo is the portable fast block compression main loop.
// It backs compressBlockCore where there is no assembly encoder, and is the
// reference the assembly is tested and fuzzed against.
// Returns (-1, 0) if dst is too short.
//
//lean:requires 14 < len(src) && len(dst)+len(src) < space && sized(table, inUse) && unset(inUse)
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && sized(table, inUse) && inUse != nil
//lean:ensures (result0 < 0 ==> short(dst, src)) && (result0 >= 0 ==> valid(dst, src, 0, result0, result1))
func compressBlockCoreGo(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32) (int, int) {
	// adaptSkipLog sets how quickly the compressor begins skipping blocks when data is incompressible.
	// This significantly speeds up incompressible data and usually has very small impact on compression.
	// bytes to skip =  1 + (bytes since last match >> adaptSkipLog)
	const adaptSkipLog = 7

	get := func(h uint32, si int) int {
		h &= htSize - 1
		i := 0
		if inUse[h/32]&(1<<(h%32)) != 0 {
			i = int(table[h])
		}
		i += si &^ winMask
		if i >= si {
			// Try previous 64kiB block (negative when in first block).
			i -= winSize
		}
		return i
	}
	put := func(h uint32, si int) {
		h &= htSize - 1
		table[h] = uint16(si)
		inUse[h/32] |= 1 << (h % 32)
	}

	// si: Current position of the search.
	// anchor: Position of the current literals.
	var si, di, anchor int
	sn := len(src) - mfLimit
	if sn <= 0 {
		return 0, 0
	}
	// All loads are within src: positions searched stop mfLimit bytes before
	// its end, and candidates are earlier positions, as the table only holds
	// positions stored by this call (unused entries read as zero).
	r := newSrcReader(src)

	// Fast scan strategy: the hash table only stores the last 4 bytes sequences.
	//lean:invariant len(dst) == len(old(dst)) && same(src, old(src)) && sized(table, inUse) && inUse != nil
	//lean:invariant holds(dst, src, table, inUse, si, di, anchor) && si <= 2*len(src)
	//lean:decreases left(src, anchor, si)
	for si < sn {
		// Hash the next 6 bytes (sequence)...
		match := r.load64(src, si)
		h := blockHash(match)
		h2 := blockHash(match >> 8)

		// We check a match at s, s+1 and s+2 and pick the first one we get.
		// Checking 3 only requires us to load the source one.
		ref := get(h, si)
		ref2 := get(h2, si+1)
		put(h, si)
		put(h2, si+1)

		offset := si - ref

		if offset <= 0 || offset >= winSize || uint32(match) != r.load32(src, ref) {
			// No match. Start calculating another hash.
			// The processor can usually do this out-of-order.
			h = blockHash(match >> 16)
			ref3 := get(h, si+2)

			// Check the second match at si+1
			si += 1
			offset = si - ref2

			if offset <= 0 || offset >= winSize || uint32(match>>8) != r.load32(src, ref2) {
				// No match. Check the third match at si+2
				si += 1
				offset = si - ref3
				put(h, si)

				if offset <= 0 || offset >= winSize || uint32(match>>16) != r.load32(src, ref3) {
					// Skip one extra byte (at si+3) before we check 3 matches again.
					si += 2 + (si-anchor)>>adaptSkipLog
					continue
				}
			}
		}

		// Match found.
		lLen := si - anchor // Literal length.
		// We already matched 4 bytes.
		mLen := 4

		// Extend backwards if we can, reducing literals.
		tOff := si - offset - 1
		//lean:invariant anchor <= si && si <= sn+1 && lLen == si-anchor && tOff == si-offset-1 && 0 <= tOff+1
		//lean:invariant 4 <= mLen && si+mLen == entry(si)+4 && repeats(src, si, offset, mLen)
		//lean:decreases lLen
		for lLen > 0 && tOff >= 0 && src[si-1] == src[tOff] {
			si--
			tOff--
			lLen--
			mLen++
		}

		// Add the match length, so we continue search at the end.
		// Use mLen to store the offset base.
		si, mLen = si+mLen, si+minMatch

		// Find the longest match by looking by batches of 8 bytes.
		//lean:invariant mLen <= si && entry(si) <= si && si <= sn+5 && repeatsTo(src, mLen, offset, si)
		//lean:decreases sn - si
		for si+8 <= sn {
			x := r.load64(src, si) ^ r.load64(src, si-offset)
			if x == 0 {
				si += 8
			} else {
				// Stop is first non-zero byte.
				si += bits.TrailingZeros64(x) >> 3
				break
			}
		}

		mLen = si - mLen
		if di >= len(dst) {
			return -1, 0
		}
		// Token: literal length in the high nibble, match length in the low.
		tok := byte(0xF)
		if mLen < 0xF {
			tok = byte(mLen)
		}

		// Encode literals length.
		if lLen < 0xF {
			dst[di] = tok | byte(lLen<<4)
		} else {
			dst[di] = tok | 0xF0
			di++
			l := lLen - 0xF
			//lean:invariant len(dst) == len(old(dst)) && literalRun(dst, src, di, anchor, lLen, mLen, l)
			//lean:decreases l
			for ; l >= 0xFF && di < len(dst); l -= 0xFF {
				dst[di] = 0xFF
				di++
			}
			if di >= len(dst) {
				return -1, 0
			}
			dst[di] = byte(l)
		}
		di++

		// Literals.
		if di+lLen > len(dst) {
			return -1, 0
		}
		copy(dst[di:di+lLen], src[anchor:anchor+lLen])
		di += lLen + 2
		anchor = si

		// Encode offset.
		if di > len(dst) {
			return -1, 0
		}
		dst[di-2], dst[di-1] = byte(offset), byte(offset>>8)

		// Encode match length part 2.
		if mLen >= 0xF {
			//lean:invariant len(dst) == len(old(dst)) && lengthRun(dst, src, si, di, mLen)
			//lean:decreases mLen
			for mLen -= 0xF; mLen >= 0xFF && di < len(dst); mLen -= 0xFF {
				dst[di] = 0xFF
				di++
			}
			if di >= len(dst) {
				return -1, 0
			}
			dst[di] = byte(mLen)
			di++
		}
		// Check if we can load next values.
		if si >= sn {
			break
		}
		// Hash match end-2
		h = blockHash(r.load64(src, si-2))
		put(h, si-2)
	}
	return di, anchor
}

// blockHash hashes 4 bytes into a value < winSize.
//
//lean:ensures hashes(x, result)
func blockHashHC(x uint32) uint32 {
	const hasher uint32 = 2654435761 // Knuth multiplicative hash.
	return x * hasher >> (32 - winSizeLog)
}

// CompressorHC holds the match finder state for the high compression mode.
//
// Positions are stored in the narrowest type that can hold them: 16 bits for
// inputs of up to winSize bytes, 32 bits otherwise. Keeping the tables small
// matters because following the hash chain is dominated by cache misses.
type CompressorHC struct {
	small hcTables[uint16]
	large *hcTables[int32] // Allocated on first use.
	// Whether the tables have been used and need to be reset before reuse.
	smallDirty, largeDirty bool
	dict                   *hcDict // for CompressBlockWithDict
}

// adaptSkipLogHC sets how quickly the compressor begins skipping blocks when data is incompressible.
// This significantly speeds up incompressible data and usually has very small impact on compression.
// bytes to skip =  1 + (bytes since last match >> adaptSkipLogHC)
const adaptSkipLogHC = 7

type hcPosition interface {
	uint16 | int32
}

type hcTables[T hcPosition] struct {
	// hashTable: stores the last position found for a given hash, or 0.
	hashTable [htSize]T
	// chainTable: stores, for each position in the window, the previous
	// position with the same hash. An entry is always written when its
	// position is inserted, before it can be read, so it never needs to be
	// reset.
	chainTable [winSize]T
	// start is where compression starts in the source; what precedes it is
	// a dictionary. Always 0 in the small tables.
	start int
}

// hcSeq is a match of mLen bytes at pos, with the bytes offset before it. mLen
// is 0 if there is none.
type hcSeq struct {
	pos, mLen, offset int32
}

// hcUnsetMax is the longest source after which CompressBlock calls unset,
// rather than zero the whole hashTable before the next one. For 1 KiB, that is
// slower on some CPUs.
const hcUnsetMax = 768

// unset zeroes the entries of hashTable that compressing src has set.
//
//lean:requires usable(t) && wide(t, src) && placed(t, src, 0) && len(src) <= 2147483647
//lean:ensures empty(t)
func (t *hcTables[T]) unset(src []byte) {
	//lean:invariant usable(t) && placed(t, src, i) && 0 <= i && i <= len(src)
	//lean:decreases len(src) - i
	for i := 0; i+minMatch <= len(src); i++ {
		t.hashTable[blockHashHC(binary.LittleEndian.Uint32(src[i:]))] = 0
	}
}

// nextGo adds the positions from up to and including si to the tables, and
// finds the longest match that covers si, starts at low or later, and is
// longer than longest, which is at least minMatch-1. It keeps the first of
// the longest.
//
// If longest is minMatch-1 and there is no match, it goes on from later
// positions below sn. If there is one, it puts it in seqs and goes on after
// it, for any match, until seqs is full. It returns the number of matches and
// the last position it looked at, and has added none after that. If longest
// is more, seqs must have length 1.
//
//lean:requires sound(t, src, from) && wide(t, src) && from <= si && 0 <= low && low <= si && si < sn && sn+14 <= len(src) && len(src) <= 2147483647
//lean:requires 3 <= longest && low+longest+5 <= len(src) && 1 <= len(seqs) && (longest != 3 ==> len(seqs) == 1)
//lean:ensures soundTo(t, src, searched) && keepsStart(t, old(t)) && si <= searched && searched < sn && (longest != 3 ==> searched == si)
//lean:ensures same(src, old(src)) && len(seqs) == len(old(seqs)) && 0 <= n && n <= len(seqs) && findsTo(src, seqs, n, low, longest, searched)
func (t *hcTables[T]) nextGo(src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) (n, searched int) {
	// All loads are within src: positions searched are below sn, mfLimit
	// bytes before its end, matches end at most 7 bytes past sn, and
	// candidates are earlier positions.
	r := newSrcReader(src)
	//lean:invariant sound(t, src, from) && keepsStart(t, old(t)) && same(src, old(src)) && len(seqs) == len(old(seqs)) && 0 <= n && n < len(seqs)
	//lean:invariant from <= si && old(si) <= si && si < sn && 0 <= low && low <= si && longest == old(longest) && low+longest+5 <= len(src)
	//lean:invariant (longest != 3 ==> si == old(si)) && upTo(src, seqs, n, old(low), longest, si, low)
	//lean:decreases sn - si
	for {
		//lean:invariant sound(t, src, from) && keepsStart(t, old(t)) && from <= si
		//lean:decreases si - from
		for ; from < si; from++ {
			h := blockHashHC(r.load32(src, from))
			t.chainTable[from&winMask] = t.hashTable[h]
			t.hashTable[h] = T(from)
		}
		h := blockHashHC(r.load32(src, si))
		next := int(t.hashTable[h])
		t.chainTable[si&winMask] = T(next)
		t.hashTable[h] = T(si)

		// The match has at most maxBack bytes before si, so one longer than
		// longest includes the 4 bytes that end at longest-maxBack from si.
		// Comparing them, or the first 4, rejects most candidates.
		best, maxBack := longest, si-low
		back, offset := 0, 0
		end := max(0, best-maxBack-3)
		tail := r.load32(src, si+end)

		// The comparison advances 8 bytes at a time while ml < sn-si, so no
		// match can go further than sn-si rounded up to a multiple of 8.
		maxLen := (sn - si + 7) &^ 7
		//lean:invariant walks(t, si, next) && leads(src, si, low, sn, longest, best, back, offset)
		//lean:invariant 0 <= end && (end == 0 || end <= best-maxBack-3) && loadsAt(src, si, end, tail)
		//lean:decreases try
		for try := depth; try > 0 && next > 0 && si-next < winSize; try-- {
			// Load the following position first: it does not depend on the
			// comparison, and the walk is bound by these dependent loads.
			cand := next
			next = int(t.chainTable[next&winMask])
			if r.load32(src, cand+end) != tail {
				continue
			}
			ml := 0
			//lean:invariant 0 <= ml && ml <= maxLen && equal(src, cand, si, ml) && (ml%8 == 0 || differs(src, cand, si, ml))
			//lean:invariant ended() ==> ml >= maxLen || differs(src, cand, si, ml)
			//lean:decreases maxLen - ml
			for ml < maxLen {
				if x := r.load64(src, cand+ml) ^ r.load64(src, si+ml); x != 0 {
					ml += bits.TrailingZeros64(x) >> 3
					break
				}
				ml += 8
			}
			if ml+maxBack <= best {
				continue
			}
			b, limit := 0, min(maxBack, cand)
			//lean:invariant 0 <= b && b <= limit && equalBack(src, cand, si, b)
			//lean:decreases limit - b
			for b < limit && src[si-b-1] == src[cand-b-1] {
				b++
			}
			if ml+b <= best {
				continue
			}
			best, back, offset = ml+b, b, si-cand
			if ml >= maxLen {
				break
			}
			if e := best - maxBack - 3; e > 0 {
				end = e
				tail = r.load32(src, si+end)
			}
		}
		if offset != 0 {
			seqs[n] = hcSeq{int32(si - back), int32(best), int32(offset)}
			n++
			searched, si = si, si-back+best
			if n == len(seqs) || si >= sn {
				return n, searched
			}
			from = max(searched+1, si-winSize)
			low, longest = si, minMatch-1
			continue
		}
		searched = si
		if longest >= minMatch {
			return n, searched
		}
		si += 1 + (si-low)>>adaptSkipLogHC
		if si >= sn {
			return n, searched
		}
		from = si
	}
}

// matchLength returns the length of the match between src[cand:] and
// src[si:], comparing 8 bytes at a time while fewer than sn-si bytes match.
//
//lean:requires 0 <= cand && cand <= si && si < space && sn+7 <= len(src) && len(src) < space && -14 <= sn
//lean:ensures 0 <= result && equal(src, cand, si, result) && (result == 0 || si+result <= sn+7)
func matchLength(src []byte, cand, si, sn int) int {
	ml := 0
	//lean:invariant 0 <= ml && equal(src, cand, si, ml) && (ml == 0 || si+ml <= sn+7)
	//lean:decreases sn - si - ml + 8
	for ml < sn-si {
		x := binary.LittleEndian.Uint64(src[cand+ml:]) ^ binary.LittleEndian.Uint64(src[si+ml:])
		if x != 0 {
			// Stop is first non-zero byte.
			return ml + bits.TrailingZeros64(x)>>3
		}
		ml += 8
	}
	return ml
}

// optimalML is the longest match whose length fits in the token.
const optimalML = 0xF - 1 + minMatch

// end returns where m ends.
//
//lean:requires 0 <= m.pos + m.mLen && m.pos + m.mLen <= 2147483647
//lean:ensures result == int(m.pos) + int(m.mLen)
func (m hcSeq) end() int { return int(m.pos + m.mLen) }

// after returns m, which starts after m1, moved to leave m1 up to optimalML
// bytes if both can keep at least minMatch.
//
//lean:requires 0 <= m1.pos && m1.pos <= m.pos && 4 <= m.mLen && 4 <= m1.mLen && m.pos + m.mLen <= 2147483647
//lean:ensures isAfter(m, m1, result)
func (m hcSeq) after(m1 hcSeq) hcSeq {
	gap := m.pos - m1.pos
	if gap < optimalML {
		if d := min(m1.mLen, optimalML, gap+m.mLen-minMatch) - gap; d > 0 {
			m.pos += d
			m.mLen -= d
		}
	}
	return m
}

// until returns m, cut to end at pos if it is longer.
//
//lean:requires 0 <= m.pos && m.pos <= pos
//lean:ensures isUntil(m, pos, result)
func (m hcSeq) until(pos int32) hcSeq {
	m.mLen = min(m.mLen, pos-m.pos)
	return m
}

// encodeHC encodes seqs, the first of which has literals from anchor, to
// dst[di:]. It panics if dst is too short.
//
//lean:on_panic tight(old(dst), old(src), old(di), old(anchor))
//lean:requires len(src) < 281474976710656 && len(dst) < 281474976710656 && todo(dst, di, dst, src, seqs, di, anchor, 0, anchor)
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src))
//lean:ensures added(old(dst), old(di), old(anchor), dst, src, result0, result1) && ends(seqs, old(anchor), result1)
//lean:invariant len(dst) == len(old(dst)) && same(src, old(src))
func encodeHC(dst, src []byte, di, anchor int, seqs ...hcSeq) (int, int) {
	//lean:invariant (forall k int :: k == iterations() ==> todo(old(dst), old(di), dst, src, seqs, di, anchor, k, old(anchor)))
	for _, s := range seqs {
		mLen := int(s.mLen) - minMatch // Match length does not include minMatch.
		lLen := int(s.pos) - anchor
		if mLen < 0xF {
			dst[di] = byte(mLen)
		} else {
			dst[di] = 0xF
		}

		// Encode literals length.
		if lLen < 0xF {
			dst[di] |= byte(lLen << 4)
		} else {
			dst[di] |= 0xF0
			di++
			l := lLen - 0xF
			//lean:invariant litRun(old(dst), old(di), old(anchor), dst, src, di, anchor, lLen, mLen, l)
			//lean:decreases l
			for ; l >= 0xFF; l -= 0xFF {
				dst[di] = 0xFF
				di++
			}
			dst[di] = byte(l)
		}
		di++

		// Encode offset. This checks that dst has room for the literals too.
		di += lLen + 2
		dst[di-2], dst[di-1] = byte(s.offset), byte(s.offset>>8)

		// Literals.
		copy(dst[di-2-lLen:di-2], src[anchor:anchor+lLen])
		anchor = int(s.pos) + int(s.mLen)

		// Encode match length part 2.
		if mLen >= 0xF {
			//lean:invariant matchRun(old(dst), old(di), old(anchor), dst, src, s, di, mLen)
			//lean:decreases mLen
			for mLen -= 0xF; mLen >= 0xFF; mLen -= 0xFF {
				dst[di] = 0xFF
				di++
			}
			dst[di] = byte(mLen)
			di++
		}
	}
	return di, anchor
}

// hcDepths is how many candidates Level1 to Level9 compare at most in a
// search.
var hcDepths = [...]int{8, 9, 10, 11, 12, 13, 14, 15, 16}

// hcDepth returns the search depth for level, and whether to look ahead.
// Level1 to Level9 are powers of two from 1<<9, and 0 means Level9. Looking
// ahead makes a shallow search compress better than a deep one without. A
// smaller level is itself the depth: it asks for speed, so it does not look
// ahead.
//
//lean:ensures 1 <= depth
func hcDepth(level CompressionLevel) (depth int, lookahead bool) {
	const level1 = 1 << 9
	switch {
	case level == 0:
		return hcDepths[len(hcDepths)-1], true
	case level < level1:
		return int(level), false
	}
	return hcDepths[min(bits.Len32(uint32(level)/level1), len(hcDepths))-1], true
}

// hcSeqs is how many matches compressBlockHC takes at once without looking
// ahead, to spread the cost of a call into assembly.
const hcSeqs = 64

// Looking ahead costs a search, and seldom finds a longer match in some data.
// compressBlockHC stops after maxCredit failures, if not for the successes,
// each of which makes up for hcHit of them. It then tries again after every
// hcSeqs matches.
const hcHit, maxCredit = 3, 16

var compressorHCPool = sync.Pool{New: func() any { return new(CompressorHC) }}

func CompressBlockHC(src, dst []byte, depth CompressionLevel) (int, error) {
	c := compressorHCPool.Get().(*CompressorHC)
	n, err := c.CompressBlock(src, dst, depth)
	compressorHCPool.Put(c)
	return n, err
}

//lean:requires readyHC(c) && len(src) < 281474976710656 && len(dst) < 281474976710656
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && readyHC(c) && keepsDictHC(c, old(c))
//lean:ensures result0 >= 0 && (result1 != nil ==> result0 == 0)
//lean:ensures result1 == nil && result0 > 0 ==> block(dst, src, result0)
//lean:ensures result1 == nil && result0 <= 0 ==> short(dst, src)
//lean:ensures result1 != nil ==> short(dst, src) || len(src) > 2147483647
func (c *CompressorHC) CompressBlock(src, dst []byte, depth CompressionLevel) (int, error) {
	// Zero out reused tables to avoid non-deterministic output (issue #65).
	if len(src) <= winSize {
		if c.smallDirty {
			c.small.hashTable = [htSize]uint16{}
		}
		c.smallDirty = true
		if len(src) > hcUnsetMax {
			return compressBlockHC(&c.small, src, dst, depth)
		}
		n, err := c.small.compressShort(src, dst, depth)
		c.smallDirty = err != nil
		return n, err
	}
	if int64(len(src)) > math.MaxInt32 {
		// Positions are stored as int32.
		return 0, lz4errors.ErrInvalidSourceShortBuffer
	}
	if c.large == nil {
		c.large = new(hcTables[int32])
	} else if c.largeDirty {
		c.large.hashTable = [htSize]int32{}
	}
	c.largeDirty = true
	c.large.start = 0
	return compressBlockHC(c.large, src, dst, depth)
}

// compressShort is compressBlockHC for a src of at most hcUnsetMax bytes. If it
// does not fail, it leaves only zeros in hashTable. It is not inlined, because
// longer sources should not pay for its buffer.
//
//lean:requires empty(t) && wide(t, src) && len(src) <= 768 && len(dst) < 281474976710656
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && usable(t)
//lean:ensures result0 >= 0 && (result1 != nil ==> result0 == 0)
//lean:ensures result1 == nil ==> empty(t)
//lean:ensures result1 == nil && result0 > 0 ==> block(dst, src, result0)
//lean:ensures result1 != nil || result0 <= 0 ==> short(dst, src)
//go:noinline
func (t *hcTables[T]) compressShort(src, dst []byte, level CompressionLevel) (int, error) {
	// unset must see the bytes that were compressed, even if the caller
	// changes src meanwhile: an entry left behind could point outside the
	// next source.
	s := make([]byte, 0, hcUnsetMax)
	s = append(s, src...)
	n, err := compressBlockHC(t, s, dst, level)
	if err == nil {
		t.unset(s)
	}
	return n, err
}

// longer returns the match that next finds, in seqs of length 1, or none if si
// is too close to the end.
//
//lean:requires sound(t, src, from) && wide(t, src) && from <= si && 0 <= low && low <= si && sn+14 <= len(src) && len(src) <= 2147483647
//lean:requires 3 <= longest && low+longest+5 <= len(src) && 1 <= depth && len(seqs) == 1
//lean:ensures sound(t, src, result1) && keepsStart(t, old(t)) && from <= result1 && (longest != 3 ==> result1 <= si+1) && (result0.mLen != 0 ==> found(src, result0, low, longest, result1))
//lean:ensures same(src, old(src)) && len(seqs) == 1 && (si >= sn && result0.mLen == 0 && result1 == from || si < sn && from < result1 && result1 <= sn)
func (t *hcTables[T]) longer(src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) (hcSeq, int) {
	if si >= sn {
		return hcSeq{}, from
	}
	n, from := t.next(src, seqs, from, si, low, sn, longest, depth)
	if n == 0 {
		return hcSeq{}, from
	}
	return seqs[0], from
}

// compressBlockHC compresses src[t.start:]. Matches may refer to
// src[:t.start], a dictionary, whose positions must already be in t.
// t.start is a field rather than an argument so that it does not take a
// register in the loop.
//
//lean:requires sound(t, src, t.start) && wide(t, src) && len(src) <= 2147483647 && len(dst) < 281474976710656
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && whole(t) && keepsStart(t, old(t))
//lean:ensures size >= 0 && (err != nil ==> size == 0)
//lean:ensures err == nil ==> swept(t, src)
//lean:ensures err == nil && size > 0 ==> blockFor(dst, src, old(t.start), size)
//lean:ensures err != nil || size <= 0 ==> shortFor(dst, src, old(t.start))
//lean:invariant len(dst) == len(old(dst)) && same(src, old(src)) && keepsStart(t, old(t))
func compressBlockHC[T hcPosition](t *hcTables[T], src, dst []byte, level CompressionLevel) (size int, err error) {
	defer recoverBlock(&err)
	// Short destinations are caught by bounds checks, recovered above.

	// Return 0, nil only if the destination buffer size is < CompressBlockBound.
	isNotCompressible := len(dst) < CompressBlockBound(len(src)-t.start)

	si, di, anchor := t.start, 0, t.start
	sn := len(src) - mfLimit
	depth, lookahead := hcDepth(level)
	credit := 0
	if lookahead {
		credit = maxCredit
	}
	var seqs [hcSeqs]hcSeq
	if sn <= si {
		goto lastLiterals
	}

	//lean:invariant len(seqs) == 64 && si == anchor
	//lean:invariant written(dst, src, old(t.start), di, anchor) && sound(t, src, from) && from <= anchor && from <= sn
	//lean:decreases sn - from
	for from := si; si < sn; si = anchor {
		if credit == 0 {
			var n int
			n, from = t.next(src, seqs[:], from, si, anchor, sn, minMatch-1, depth)
			di, anchor = encodeHC(dst, src, di, anchor, seqs[:n]...)
			if n < len(seqs) {
				goto matched
			}
			if lookahead {
				credit = 1
			}
			continue
		}

		// This chooses between overlapping matches as level 3 and up of the
		// C library do (LZ4HC_compress_hashChain).
		var m1, m2, m3 hcSeq
		m1, from = t.longer(src, seqs[:1], from, si, anchor, sn, minMatch-1, depth)
		if m1.mLen == 0 {
			goto matched
		}
		// m0 is the first m1, in case a better one leaves room for it.
		m0 := m1

		//lean:invariant len(seqs) == 64
		//lean:invariant written(dst, src, old(t.start), di, anchor) && sound(t, src, from) && entry(from) <= from && from <= sn && atSearch2(src, m0, m1, from, anchor)
		//lean:decreases sn - from
	search2:
		m2, from = t.longer(src, seqs[:1], from, m1.end()-2, int(m1.pos), sn, int(m1.mLen), depth)
		if m2.mLen == 0 {
			credit--
			di, anchor = encodeHC(dst, src, di, anchor, m1)
			continue
		}
		credit = min(credit+hcHit, maxCredit)
		if m0.pos < m1.pos && m2.pos < m1.pos+m0.mLen {
			m1 = m0
		}
		if m2.pos-m1.pos < 3 {
			// No room for m1.
			m1 = m2
			goto search2
		}

		//lean:invariant len(seqs) == 64
		//lean:invariant written(dst, src, old(t.start), di, anchor) && sound(t, src, from) && entry(from) <= from && from <= sn && atSearch3(src, m1, m2, from, anchor)
		//lean:decreases sn - from
	search3:
		m2 = m2.after(m1)
		m3, from = t.longer(src, seqs[:1], from, m2.end()-3, int(m2.pos), sn, int(m2.mLen), depth)
		if m3.mLen == 0 {
			di, anchor = encodeHC(dst, src, di, anchor, m1.until(m2.pos), m2)
			continue
		}
		if end := m1.pos + m1.mLen; m3.pos < end+3 {
			// No room for m2 after m1.
			if m3.pos < end {
				m2 = m3
				goto search3
			}
			if d := end - m2.pos; d > 0 {
				m2.pos += d
				m2.mLen -= d
				if m2.mLen < minMatch {
					m2 = m3
				}
			}
			di, anchor = encodeHC(dst, src, di, anchor, m1)
			m0, m1 = m2, m3
			goto search2
		}
		di, anchor = encodeHC(dst, src, di, anchor, m1.until(m2.pos))
		m1, m2 = m2, m3
		goto search3
	}

	//lean:invariant len(dst) == len(old(dst)) && same(src, old(src)) && written(dst, src, old(t.start), di, anchor) && whole(t) && keepsStart(t, old(t)) && swept(t, src)
matched:
	if isNotCompressible && di == 0 { // no sequence written
		// Incompressible.
		return 0, nil
	}

	// Last literals.
lastLiterals:
	lLen := len(src) - anchor
	if lLen < 0xF {
		dst[di] = byte(lLen << 4)
	} else {
		dst[di] = 0xF0
		di++
		lLen -= 0xF
		//lean:invariant run(dst, src, old(t.start), di, anchor, lLen)
		//lean:decreases lLen
		for ; lLen >= 0xFF; lLen -= 0xFF {
			dst[di] = 0xFF
			di++
		}
		dst[di] = byte(lLen)
	}
	di++

	// Write the last literals.
	if isNotCompressible && di >= anchor-t.start {
		// Incompressible.
		return 0, nil
	}
	if di+len(src)-anchor > len(dst) {
		return 0, lz4errors.ErrInvalidSourceShortBuffer
	}
	di += copy(dst[di:], src[anchor:])
	return di, nil
}
