//go:build lean

package xxh32

// These name what the contract of update and the invariants of loops say. Lean checks that they are enough, so nobody has to trust them.

// arrays is that v is not nil, and that v and buf have the lengths of their types.
//
//lean:def v ≠ none ∧ (v.getD default).data.size = 4 ∧ ∀ b, buf = some b → b.data.size = 16
func arrays(v *[4]uint32, buf *[16]byte) bool { return true }

// updated is that v is v0 after all whole stripes of buf, if it is not nil, and then input.
//
//lean:def v ≠ none ∧ (v.getD default).data.size = 4 ∧ Fmt.XXH32.lanesOf ((v.getD default).data.toList.map (·.toBitVec)) = (Fmt.XXH32.stripes (buf.elim [] Bridge.bytes ++ Bridge.bytes input).length (Fmt.XXH32.lanesOf ((v0.getD default).data.toList.map (·.toBitVec))) (buf.elim [] Bridge.bytes ++ Bridge.bytes input)).1
func updated(v0 *[4]uint32, buf *[16]byte, input []byte, v *[4]uint32) bool { return true }

// mixes is that Sum32 gives the right hash if it goes on from h with what xxh.buf has from p on.
//
//lean:def ∀ data, holds xxh data → (Fmt.XXH32.avalanche (Fmt.XXH32.tail h.toBitVec (((Bridge.bytes (xxh.getD default).buf).take (xxh.getD default).bufused.toInt.toNat).drop p.toInt.toNat))).toNat = Fmt.xxh32 (Bridge.bytes data)
func mixes(xxh *XXHZero, p int, h uint32) bool { return true }
