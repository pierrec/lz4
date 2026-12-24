//go:build !((amd64 || arm64) && gc && !noasm && !nounsafe && !purego)

package lz4block

// next is nextGo, but skips positions that are already out of the window, and
// returns the next position to add to the tables.
func (t *hcTables[T]) next(src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) (int, int) {
	n, searched := t.nextGo(src, seqs, max(from, si-winSize), si, low, sn, longest, depth)
	return n, searched + 1
}
