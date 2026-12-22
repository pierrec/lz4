//go:build (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

// compressBlockChunk is the loop of compressBlockCoreGo from si, with the
// output so far in dst[:di] and the literals from anchor on pending. It returns
// at the first position it would search at or past stop, or a negative nextDi if
// dst is too short.
//
//go:noescape
func compressBlockChunk(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, stop, di, anchor int) (nextSi, nextDi, nextAnchor int)

// chunkSize is how much of src each call into assembly compresses. Go cannot
// preempt assembly, so a call for a whole 4 MiB block would hold up every
// stop-the-world, such as for garbage collection, by milliseconds.
const chunkSize = 64 << 10

// compressBlockCore is compressBlockCoreGo in assembly.
func compressBlockCore(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32) (di, anchor int) {
	sn := len(src) - mfLimit
	for si := 0; si < sn && di >= 0; {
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
		inUse[h/32] |= 1 << (h % 32)
	}
	return compressBlockChunk(dst, src, table, inUse, si, stop, di, anchor)
}
