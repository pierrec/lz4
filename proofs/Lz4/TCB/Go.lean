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

/-! What the two compressors keep of a dictionary of `n` bytes from one call to the next: only which positions its index has. The bytes there
may change, because a compressor compares them before it uses a match. -/
namespace DictGo
/-- `Fast`: each entry of `table` in use is a position with 8 bytes from there on. -/
def Indexed (table : Slice UInt16) (inUse : Slice UInt32) (n : Nat) : Prop := table.data.size = 65536 ∧ inUse.data.size = 2048 ∧
  (n ≠ 0 → ∀ h : Nat, h < 65536 → (inUse.data[h / 32]!).toNat.testBit (h % 32) = true → (table.data[h]!).toNat + 8 ≤ n)
/-- HC: each entry of `hash` is 0 or a position with 4 bytes from there on, and the entry in `chain` of each such position is 0 or an earlier one. -/
def IndexedHC (hash chain : Slice Int32) (n : Nat) : Prop := hash.data.size = 65536 ∧ chain.data.size = 65536 ∧
  (∀ h : Nat, h < 65536 → HcGo.entry hash.data[h]! = 0 ∨ HcGo.entry hash.data[h]! + 4 ≤ n) ∧
  ∀ p : Nat, p + 4 ≤ n → HcGo.entry chain.data[p]! = 0 ∨ HcGo.entry chain.data[p]! < p
end DictGo
