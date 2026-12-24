//go:build (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

// compressBlockChunk is the loop of compressBlockCoreGo from si, with the
// output so far in dst[:di] and the literals from anchor on pending. It returns
// at the first position it would search at or past stop, or a negative nextDi if
// dst is too short. If inUse is nil, all entries of table count as set.
//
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
func compressBlockCore(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32) (di, anchor int) {
	sn := len(src) - mfLimit
	si := 0
	if len(src) >= minLarge {
		si, di, anchor = compressChunk(dst, src, table, inUse, 0, probeSize, 0, 0)
		// Start again if the last match was recent, and not so long that
		// little of the block may be left.
		if di >= 0 && si-anchor < 512 && si < 2*probeSize {
			clear(table[:])
			si, di, anchor, inUse = 0, 0, 0, nil
		}
	}
	for si < sn && di >= 0 {
		si, di, anchor = compressChunk(dst, src, table, inUse, si, min(sn, si+chunkSize), di, anchor)
	}
	return di, anchor
}

// compressChunk must not be inlined: the check on entry to a Go function is
// where the scheduler can stop this goroutine between chunks.
//
//go:noinline
func compressChunk(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, stop, di, anchor int) (int, int, int) {
	if si > 0 && si == anchor {
		// The last call stopped after a match, before hashing its end-2.
		h := blockHash(newSrcReader(src).load64(src, si-2)) & (htSize - 1)
		table[h] = uint16(si - 2)
		if inUse != nil {
			inUse[h/32] |= 1 << (h % 32)
		}
	}
	checkFast(dst, src, table, inUse, si, stop, di, anchor)
	return compressBlockChunk(dst, src, table, inUse, si, stop, di, anchor)
}
