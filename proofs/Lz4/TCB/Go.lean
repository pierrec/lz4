import Go2Lean
import Lz4.TCB.Vars
/-! **Trusted**: Go's values, as go2lean models them, in the terms of `Vars.lean`, and as `internal/lz4block/contract_lean.go` has them. -/
open Go2Lean (Slice)
namespace Bridge
def bytes (s : Slice UInt8) : List (BitVec 8) := s.data.toList.map (·.toBitVec)
def nums16 (s : Slice UInt16) : List Nat := s.data.toList.map (·.toNat)
def nums32 (s : Slice UInt32) : List Nat := s.data.toList.map (·.toNat)
/-- What `compressBlockChunk` works on. `inUse` may be nil. -/
def vars (dst src : Slice UInt8) (table : Option (Slice UInt16)) (inUse : Option (Slice UInt32)) : Lz4.Enc.Vars :=
  ⟨bytes dst, bytes src, nums16 (table.getD default), inUse.map nums32⟩
end Bridge

namespace HcGo
open Lz4.Hc (Match)
open Bridge (bytes)
/-- An entry of a table, as the assembly reads it: unsigned, in at most 4 bytes. -/
def entry {T : Type} [Go2Lean.GoInteger T] (x : T) : Nat := (Go2Lean.GoInteger.toGoInt x % 4294967296).toNat
/-- An `hcSeq` as the assembly writes it, in unsigned words. -/
def word (m : Int × Int × Int) : Match := ⟨(m.1 % 4294967296).toNat, (m.2.1 % 4294967296).toNat, (m.2.2 % 4294967296).toNat⟩
/-- All that a call of the assembly works on. -/
def vars {T : Type} [Go2Lean.GoInteger T] (src : Slice UInt8) (hash chain : Option (Slice T)) (l : List (Int × Int × Int)) : Lz4.Hc.Vars :=
  ⟨bytes src, (hash.getD default).data.toList.map entry, (chain.getD default).data.toList.map entry, l.map word⟩
/-- What `CompressBlock` keeps of its tables from one call to the next. -/
def Ready {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (hash chain : Slice T) (start : Int) (dirty : Bool) : Prop :=
  hash.data.size = 65536 ∧ chain.data.size = 65536 ∧ start = 0 ∧ (dirty = false → ∀ h : Nat, h < 65536 → entry hash.data[h]! = 0)
end HcGo
