//go:build (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

import "unsafe"

//go:noescape
func hcNext16(src *byte, hash, chain *[htSize]uint16, from, si, anchor, sn, depth, runAt int) (pos, mLen, offset int)

//go:noescape
func hcNext32(src *byte, hash, chain *[htSize]uint32, from, si, anchor, sn, depth, runAt int) (pos, mLen, offset int)

// next is nextGo in assembly.
func (t *hcTables[T]) next(src []byte, from, si, anchor, sn int, depth CompressionLevel, runAt int) (pos, mLen, offset int) {
	hash, chain := unsafe.Pointer(&t.hashTable), unsafe.Pointer(&t.chainTable)
	// The size of T is a constant in each instantiation.
	if unsafe.Sizeof(T(0)) == 2 {
		return hcNext16(&src[0], (*[htSize]uint16)(hash), (*[winSize]uint16)(chain), from, si, anchor, sn, int(depth), runAt)
	}
	return hcNext32(&src[0], (*[htSize]uint32)(hash), (*[winSize]uint32)(chain), from, si, anchor, sn, int(depth), runAt)
}
