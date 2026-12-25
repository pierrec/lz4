//go:build (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

import "unsafe"

//go:noescape
func hcNext16(src *byte, hash, chain *[htSize]uint16, seqs *hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int)

//go:noescape
func hcNext32(src *byte, hash, chain *[htSize]uint32, seqs *hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int)

// next is nextGo in assembly, but skips positions that are already out of the
// window, and returns the next position to add to the tables.
//
//lean:trusted
//lean:requires sound(t, from) && wide(t, src) && from <= si && 0 <= low && low <= si && si < sn && sn+14 <= len(src) && len(src) <= 2147483647
//lean:requires 3 <= longest && low+longest+5 <= len(src) && 1 <= depth && 1 <= len(seqs) && len(seqs) <= 64 && (longest != 3 ==> len(seqs) == 1)
//lean:ensures sound(t, result1) && from < result1 && si < result1 && result1 <= sn && (longest != 3 ==> result1 == si+1)
//lean:ensures same(src, old(src)) && len(seqs) == len(old(seqs)) && 0 <= result0 && result0 <= len(seqs) && finds(src, seqs, result0, low, longest, result1)
func (t *hcTables[T]) next(src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) (int, int) {
	const seqSize = int(unsafe.Sizeof(hcSeq{}))
	from = max(from, si-winSize)
	hash, chain := unsafe.Pointer(&t.hashTable), unsafe.Pointer(&t.chainTable)
	checkHC(t, src, seqs, from, si, low, sn, longest, depth)
	var size, searched int
	// The size of T is a constant in each instantiation.
	if unsafe.Sizeof(T(0)) == 2 {
		size, searched = hcNext16(&src[0], (*[htSize]uint16)(hash), (*[winSize]uint16)(chain), &seqs[0], from, si, low, sn, longest, depth, len(seqs)*seqSize)
	} else {
		size, searched = hcNext32(&src[0], (*[htSize]uint32)(hash), (*[winSize]uint32)(chain), &seqs[0], from, si, low, sn, longest, depth, len(seqs)*seqSize)
	}
	return size / seqSize, searched + 1
}
