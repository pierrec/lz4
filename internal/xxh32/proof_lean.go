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

// rounds is that v1 to v4 are v after all whole stripes of buf, if it is not nil, and then what comes before rest in input.
//
//lean:def ∃ n : Nat, 16 * n + rest.data.size = input.data.size ∧ Bridge.bytes rest = (Bridge.bytes input).drop (16 * n) ∧ (⟨v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec⟩ : Fmt.XXH32.Lanes) = (Fmt.XXH32.stripes (buf.elim [] Bridge.bytes ++ (Bridge.bytes input).take (16 * n)).length (Fmt.XXH32.lanesOf ((v.getD default).data.toList.map (·.toBitVec))) (buf.elim [] Bridge.bytes ++ (Bridge.bytes input).take (16 * n))).1
func rounds(v *[4]uint32, buf *[16]byte, input, rest []byte, v1, v2, v3, v4 uint32) bool { return true }

// striped is that v1 to v4 are what the hash of input has after its first p bytes, which are whole stripes.
//
//lean:def (⟨v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec⟩ : Fmt.XXH32.Lanes) = (Fmt.XXH32.stripes p.toInt.toNat Fmt.XXH32.start ((Bridge.bytes input).take p.toInt.toNat)).1
func striped(input []byte, p int, v1, v2, v3, v4 uint32) bool { return true }

// finishes is that the hash of input is right if it goes on from h with what rest has from p on.
//
//lean:def (Fmt.XXH32.avalanche (Fmt.XXH32.tail h.toBitVec ((Bridge.bytes rest).drop p.toInt.toNat))).toNat = Fmt.xxh32 (Bridge.bytes input)
func finishes(input, rest []byte, p int, h uint32) bool { return true }
