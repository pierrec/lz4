//go:build lean

//lean:import Lz4.TCB.Hash
//lean:import Lz4.TCB.Go

package xxh32

// These name what the functions here, and the methods of XXHZero, promise and ask for, so they have to be trusted. Only go2lean, which reads
// the package with the tag lean, sees this file and proof_lean.go, which has what the proofs alone need.

// holds is that xxh has taken in data, and nothing else: Holds of proofs/Lz4/TCB/Hash.lean.
//
//lean:def xxh ≠ none ∧ Fmt.XXH32.Holds ((xxh.getD default).v.data.toList.map (·.toBitVec)) (xxh.getD default).totalLen.toNat (Bridge.bytes (xxh.getD default).buf) (xxh.getD default).bufused.toInt (Bridge.bytes data)
func holds(xxh *XXHZero, data []byte) bool { return true }

// held is that xxh has taken in some data, or none, and heldValue is that too.
//
//lean:def ∃ data, holds xxh data
func held(xxh *XXHZero) bool { return true }

//lean:def held (some xxh)
func heldValue(xxh XXHZero) bool { return true }

// fresh is that xxh has taken in nothing.
//
//lean:def holds xxh default
func fresh(xxh *XXHZero) bool { return true }

// adds is that xxh has taken in input after all that xxh0 had. No slice has 2^63 bytes or more, so it says nothing of more data than that.
//
//lean:def ∀ data all, holds xxh0 data → Bridge.bytes all = Bridge.bytes data ++ Bridge.bytes input → holds xxh all
func adds(xxh0, xxh *XXHZero, input []byte) bool { return true }

// sums is that sum is the xxHash-32 of all that xxh has taken in.
//
//lean:def ∀ data, holds xxh data → sum.toNat = Fmt.xxh32 (Bridge.bytes data)
func sums(xxh *XXHZero, sum uint32) bool { return true }

// appends is that r is b, and then the xxHash-32 of all that xxh has taken in, the lowest byte first.
//
//lean:def ∀ data, holds (some xxh) data → Bridge.bytes r = Bridge.bytes b ++ Fmt.le 4 (Fmt.xxh32 (Bridge.bytes data))
func appends(xxh XXHZero, b, r []byte) bool { return true }

// sized is that the arrays in xxh have the lengths of their types.
//
//lean:def xxh ≠ none ∧ (xxh.getD default).v.data.size = 4 ∧ (xxh.getD default).buf.data.size = 16
func sized(xxh *XXHZero) bool { return true }

// checks is that sum is the xxHash-32 of input.
//
//lean:def sum.toNat = Fmt.xxh32 (Bridge.bytes input)
func checks(input []byte, sum uint32) bool { return true }

// arrays is that v is not nil, and that v and buf have the lengths of their types.
//
//lean:def v ≠ none ∧ (v.getD default).data.size = 4 ∧ ∀ b, buf = some b → b.data.size = 16
func arrays(v *[4]uint32, buf *[16]byte) bool { return true }

// updated is that v is v0 after all whole stripes of buf, if it is not nil, and then input.
//
//lean:def v ≠ none ∧ (v.getD default).data.size = 4 ∧ Fmt.XXH32.lanesOf ((v.getD default).data.toList.map (·.toBitVec)) = (Fmt.XXH32.stripes (buf.elim [] Bridge.bytes ++ Bridge.bytes input).length (Fmt.XXH32.lanesOf ((v0.getD default).data.toList.map (·.toBitVec))) (buf.elim [] Bridge.bytes ++ Bridge.bytes input)).1
func updated(v0 *[4]uint32, buf *[16]byte, input []byte, v *[4]uint32) bool { return true }
