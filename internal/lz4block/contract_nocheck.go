//go:build !(lz4contract && (amd64 || arm64) && gc && !noasm && !nounsafe && !purego)

package lz4block

// These do nothing without the lz4contract tag: see contract_check.go.

func checkDecode(dst, src, dict []byte) {}

func checkFast(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, stop, di, anchor int) {
}

func checkHC[T hcPosition](t *hcTables[T], src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) {
}
