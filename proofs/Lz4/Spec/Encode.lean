import Lz4.Spec.Format
/-! # What `compressBlockChunk` keeps from one call to the next

Not trusted: it is between the proofs of the assembly and of the Go code. -/
namespace Lz4.Enc
open Lz4.Block (Byte)

/-- The hash table: 65,536 positions modulo 2^16, and which are in use. -/
structure Table where
  pos : Nat → Nat
  used : Nat → Bool

/-- Between calls of `compressBlockChunk`: `dst[:di]`, `si`, `anchor` and the table. -/
structure State where
  out : List Byte
  si : Nat
  anchor : Nat
  t : Table

/-- What holds before and after each call. -/
structure Inv (src : List Byte) (cap : Nat) (s : State) : Prop where
  seqs : Seqs src s.out s.anchor
  fits : s.out.length ≤ cap
  anchor : s.anchor ≤ s.si
  /-- No entry is ahead of `si`, or the assembly would read before `src`. -/
  table : ∀ h, h < 65536 → s.t.used h = true → s.t.pos h ≤ s.si
end Lz4.Enc
