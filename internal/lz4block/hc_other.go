//go:build !((amd64 || arm64) && gc && !noasm && !nounsafe && !purego)

package lz4block

func (t *hcTables[T]) next(src []byte, from, si, anchor, sn int, depth CompressionLevel, runAt int) (pos, mLen, offset int) {
	return t.nextGo(src, from, si, anchor, sn, depth, runAt)
}
