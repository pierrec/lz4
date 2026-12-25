//go:build (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

//go:noescape
func hcNext16(src *byte, hash, chain *[htSize]uint16, seqs *hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int)

//go:noescape
func hcNext32(src *byte, hash, chain *[htSize]int32, seqs *hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int)

// search16 is hcNext16 on slices. Its form keeps it within the budget for
// inlining, with nothing to spare.
//
//lean:trusted
//lean:requires asks(2, src, hash, chain, seqs, from, si, low, sn, longest, depth, room) && len(seqs) <= 64
//lean:ensures gives(old(src), old(hash), old(chain), old(seqs), src, hash, chain, seqs, si, low, sn, longest, size, searched)
func search16(src []byte, hash, chain *[htSize]uint16, seqs []hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int) {
	size, searched = hcNext16(&src[0], hash, chain, &seqs[0], from, si, low, sn, longest, depth, room)
	return
}

// search32 is hcNext32 on slices. Its form keeps it within the budget for
// inlining, with nothing to spare.
//
//lean:trusted
//lean:requires asks(4, src, hash, chain, seqs, from, si, low, sn, longest, depth, room) && len(seqs) <= 64
//lean:ensures gives(old(src), old(hash), old(chain), old(seqs), src, hash, chain, seqs, si, low, sn, longest, size, searched)
func search32(src []byte, hash, chain *[htSize]int32, seqs []hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int) {
	size, searched = hcNext32(&src[0], hash, chain, &seqs[0], from, si, low, sn, longest, depth, room)
	return
}

// next is nextGo in assembly, but skips positions that are already out of the
// window, and returns the next position to add to the tables.
//
//lean:requires sound(t, from) && wide(t, src) && from <= si && 0 <= low && low <= si && si < sn && sn+14 <= len(src) && len(src) <= 2147483647
//lean:requires 3 <= longest && low+longest+5 <= len(src) && 1 <= depth && 1 <= len(seqs) && len(seqs) <= 64 && (longest != 3 ==> len(seqs) == 1)
//lean:ensures sound(t, result1) && from < result1 && si < result1 && result1 <= sn && (longest != 3 ==> result1 == si+1)
//lean:ensures same(src, old(src)) && len(seqs) == len(old(seqs)) && 0 <= result0 && result0 <= len(seqs) && finds(src, seqs, result0, low, longest, result1)
func (t *hcTables[T]) next(src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) (int, int) {
	const seqSize = 12 // bytes of an hcSeq
	from = max(from, si-winSize)
	checkHC(t, src, seqs, from, si, low, sn, longest, depth)
	var size, searched int
	switch t := any(t).(type) {
	case *hcTables[uint16]:
		size, searched = search16(src, &t.hashTable, &t.chainTable, seqs, from, si, low, sn, longest, depth, len(seqs)*seqSize)
	case *hcTables[int32]:
		size, searched = search32(src, &t.hashTable, &t.chainTable, seqs, from, si, low, sn, longest, depth, len(seqs)*seqSize)
	}
	return size / seqSize, searched + 1
}
