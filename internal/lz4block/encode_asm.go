//go:build (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

import "encoding/binary"

// compressBlockChunk is the loop of compressBlockCoreGo from si, with the
// output so far in dst[:di] and the literals from anchor on pending. It returns
// at the first position it would search at or past stop, or a negative nextDi if
// dst is too short. If inUse is nil, all entries of table count as set.
//
//lean:trusted
//lean:requires holds(dst, src, table, inUse, si, di, anchor) && si < stop && stop+14 <= len(src)
//lean:ensures chunked(old(dst), old(src), old(table), old(inUse), dst, src, table, inUse, stop, nextSi, nextDi, nextAnchor)
//go:noescape
func compressBlockChunk(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, stop, di, anchor int) (nextSi, nextDi, nextAnchor int)

// chunkSize is how much of src each call into assembly compresses. Go cannot
// preempt assembly, so a call for a whole 4 MiB block would hold up every
// stop-the-world, such as for garbage collection, by milliseconds.
const chunkSize = 64 << 10

// Without inUse each lookup is faster, but table has to be cleared, which takes
// about a microsecond. That pays off in blocks of at least minLarge bytes,
// unless they are incompressible: the search then skips most of the block. So
// compressBlockCore first compresses probeSize bytes with inUse to find out.
const (
	minLarge  = 256 << 10
	probeSize = 2 << 10
)

// compressBlockCore is compressBlockCoreGo in assembly.
//
//lean:requires 14 < len(src) && len(src) < 281474976710656 && sized(table, inUse) && unset(inUse)
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && sized(table, inUse) && inUse != nil
//lean:ensures (di < 0 ==> short(dst, src)) && (di >= 0 ==> valid(dst, src, di, anchor))
func compressBlockCore(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32) (di, anchor int) {
	si, sn := 0, len(src)-mfLimit
	if len(src) >= minLarge {
		si, di, anchor = compressChunk(dst, src, table, inUse, 0, probeSize, 0, 0)
		// Start again if the last match was recent, and not so long that
		// little of the block may be left.
		if di >= 0 && si-anchor < 512 && si < 2*probeSize {
			clear(table[:])
			return compressChunks(dst, src, table, nil, 0, 0, 0)
		}
	}
	// As compressChunks does it. Calling it would slow down small blocks.
	//
	//lean:invariant len(dst) == len(old(dst)) && same(src, old(src)) && sized(table, inUse) && (inUse == nil) == (old(inUse) == nil)
	//lean:invariant (di < 0 ==> short(dst, src)) && (di >= 0 ==> holds(dst, src, table, inUse, si, di, anchor) && si <= 2*len(src))
	//lean:decreases rest(sn, si, di)
	for si < sn && di >= 0 {
		si, di, anchor = compressChunk(dst, src, table, inUse, si, min(sn, si+chunkSize), di, anchor)
	}
	return di, anchor
}

// compressChunks compresses the rest of src from si, a chunk at a time.
//
//lean:requires 14 < len(src) && len(src) < 281474976710656 && sized(table, inUse)
//lean:requires (di < 0 ==> short(dst, src)) && (di >= 0 ==> holds(dst, src, table, inUse, si, di, anchor) && si <= 2*len(src))
//lean:ensures len(dst) == len(old(dst)) && same(src, old(src)) && sized(table, inUse) && (inUse == nil) == (old(inUse) == nil)
//lean:ensures (result0 < 0 ==> short(dst, src)) && (result0 >= 0 ==> valid(dst, src, result0, result1))
func compressChunks(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, di, anchor int) (int, int) {
	sn := len(src) - mfLimit
	//lean:invariant len(dst) == len(old(dst)) && same(src, old(src)) && sized(table, inUse) && (inUse == nil) == (old(inUse) == nil)
	//lean:invariant (di < 0 ==> short(dst, src)) && (di >= 0 ==> holds(dst, src, table, inUse, si, di, anchor) && si <= 2*len(src))
	//lean:decreases rest(sn, si, di)
	for si < sn && di >= 0 {
		si, di, anchor = compressChunk(dst, src, table, inUse, si, min(sn, si+chunkSize), di, anchor)
	}
	return di, anchor
}

// compressChunk must not be inlined: the check on entry to a Go function is
// where the scheduler can stop this goroutine between chunks.
//
//lean:requires holds(dst, src, table, inUse, si, di, anchor) && si < stop && stop+14 <= len(src) && len(src) < 281474976710656
//lean:ensures chunked(old(dst), old(src), old(table), old(inUse), dst, src, table, inUse, stop, result0, result1, result2)
//go:noinline
func compressChunk(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, stop, di, anchor int) (int, int, int) {
	if si > 0 && si == anchor {
		// The last call stopped after a match, before hashing its end-2.
		h := blockHash(binary.LittleEndian.Uint64(src[si-2:])) & (htSize - 1)
		table[h] = uint16(si - 2)
		if inUse != nil {
			inUse[h/32] |= 1 << (h % 32)
		}
	}
	checkFast(dst, src, table, inUse, si, stop, di, anchor)
	return compressBlockChunk(dst, src, table, inUse, si, stop, di, anchor)
}
