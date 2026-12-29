import Lz4.TCB.Frame
/-! **Trusted**: what the fields of an `XXHZero` in `internal/xxh32` are once it has taken in some bytes. -/
namespace Fmt.XXH32
open Lz4.Block (Byte)
/-- The four numbers of an array. -/
def lanesOf (v : List (BitVec 32)) : Lanes := ⟨v.getD 0 0, v.getD 1 0, v.getD 2 0, v.getD 3 0⟩
/-- `XXHZero{v, total, buf, used}` has taken in `s`: it has the lanes after all whole stripes, and in `buf` what is left after them. The zero
value has no lanes yet. `Write` sets them when it takes in the first byte. -/
structure Holds (v : List (BitVec 32)) (total : Nat) (buf : List Byte) (used : Int) (s : List Byte) : Prop where
  sizes : v.length = 4 ∧ buf.length = 16
  total : total = s.length
  used : used = (s.length % 16 : Nat)
  buf : buf.take (s.length % 16) = (stripes s.length start s).2
  lanes : s ≠ [] → lanesOf v = (stripes s.length start s).1
end Fmt.XXH32
