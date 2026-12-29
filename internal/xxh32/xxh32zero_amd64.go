//go:build !noasm && !purego && gc

package xxh32

// ChecksumZero returns the 32-bit hash of input.
//
//lean:trusted
//lean:reads input
//lean:requires len(input) < 1<<48
//lean:ensures checks(input, result)
//go:noescape
func ChecksumZero(input []byte) uint32

//lean:trusted
//lean:reads buf
//lean:reads input
//lean:requires arrays(v, buf) && len(input) < 1<<48
//lean:ensures updated(old(v), buf, input, v)
//go:noescape
func update(v *[4]uint32, buf *[16]byte, input []byte)
