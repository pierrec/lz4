import Lz4.TCB.Vars
import VerifiedGarbage.TCB.Mem
/-! **Trusted**: where a call of each function finds Go's values, what else is true of memory then, and what a call must leave as it was. This is
the same for amd64 and arm64. `AMD64.lean` and `ARM64.lean` say what `Call` is there. All of these are states at the first instruction after
Go's prologue, and at `RET`, or on arm64 the epilogue. -/
namespace Lz4
open VG (Mem Addr Region InRegions)

/-- What a caller sees of a machine's state. -/
structure Call where
  mem : Mem
  /-- What the code may read, and what it may read and write. -/
  rd : List Region
  wr : List Region
  sp : Addr
  /-- FP is this far above SP. Go's arguments are there, and after them the results. -/
  up : Nat
  /-- What a function that this one calls has at its SP, below its arguments: arm64's saved registers. It uses the stack from the
  same distance below SP on down. -/
  gap : Nat
  /-- The part of the frame that the code uses. -/
  frame : List Region
  /-- The registers that Go must have back, but for SP: the frame pointer, and on arm64 `g`. -/
  kept : List (BitVec 64)
namespace Call
/-- `off(FP)`, and the word there. -/
def fp (c : Call) (off : Nat) : Addr := c.sp + BitVec.ofNat 64 (c.up + off)
def word (c : Call) (off : Nat) : BitVec 64 := c.mem.readW (c.fp off) 64
/-- The word at `off` in the arguments of a function that this one calls. -/
def arg (c : Call) (off : Nat) : BitVec 64 := c.mem.readW (c.sp + BitVec.ofNat 64 (c.gap + off)) 64
/-- The `S` bytes of stack that a function that this one calls may use. -/
def Below (c : Call) (S : Nat) (x : Addr) : Prop := c.sp.toNat - c.gap - S ≤ x.toNat ∧ x.toNat < c.sp.toNat - c.gap
/-- `r` is apart from the stack from there up to `n(FP)`. -/
def Apart (c : Call) (S n : Nat) (r : Region) : Prop :=
  r.base.toNat + r.len ≤ c.sp.toNat - c.gap - S ∨ c.sp.toNat + c.up + n ≤ r.base.toNat

/-- From `v` to `t` nothing has changed but what the code may write, and at most `S` bytes of stack that it does not use itself. -/
structure Keeps (S : Nat) (v t : Call) : Prop where
  mem : ∀ x : Addr, (∀ r ∈ v.wr, ¬ r.Contains x 1) → ¬ v.Below S x → t.mem x = v.mem x
  sp : t.sp = v.sp
  kept : t.kept = v.kept

/-- What `runtime·memmove(to, from, n)` needs. -/
def MoveOk (c : Call) : Prop := InRegions c.wr (c.arg 0) (c.arg 16).toNat ∧ InRegions (c.rd ++ c.wr) (c.arg 8) (c.arg 16).toNat
/-- What it leaves, with `S` bytes of stack for itself. It copies as if by way of a buffer. Its arguments, the flags and other
registers may have changed. -/
structure Moved (S : Nat) (v t : Call) : Prop where
  rd : t.rd = v.rd
  wr : t.wr = v.wr
  sp : t.sp = v.sp
  kept : t.kept = v.kept
  mem : ∀ x : Addr, ¬ v.Below S x → ¬ (v.sp.toNat + v.gap ≤ x.toNat ∧ x.toNat < v.sp.toNat + v.gap + 24) →
    t.mem x = if (x - v.arg 0).toNat < (v.arg 16).toNat then v.mem (v.arg 8 + (x - v.arg 0)) else v.mem x
end Call

/-- `n` bytes of memory from `a`. -/
def bytes (m : Mem) (a : Addr) (n : Nat) : List (BitVec 8) := (List.range n).map fun i => m (a + BitVec.ofNat 64 i)

/-- `n` numbers of `w` bytes each from `a`. -/
def nums (w : Nat) (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m.read (a + BitVec.ofNat 64 (w * i)) w).toNat

/-! ### `decodeBlock(dst, src, dict []byte) int` -/
/-- What it is given. `S` bytes of stack are free for `memmove`. -/
structure FPre (S : Nat) (v : Call) (dst src dict : Addr) (dlen slen klen : Nat) : Prop where
  /-- If `dst` comes right after `dict`, one load may read from both. -/
  rd : v.rd = [⟨src, slen⟩, ⟨dict, klen⟩, ⟨v.fp 0, 72⟩] ++ if dict.toNat + klen = dst.toNat then [⟨dict, klen + dlen⟩] else []
  wr : v.wr = [⟨dst, dlen⟩] ++ v.frame ++ [⟨v.fp 72, 8⟩]
  a0 : v.word 0 = dst
  a8 : v.word 8 = BitVec.ofNat 64 dlen
  a24 : v.word 24 = src
  a32 : v.word 32 = BitVec.ofNat 64 slen
  a48 : v.word 48 = dict
  a56 : v.word 56 = BitVec.ofNat 64 klen
  /-- User addresses. -/
  dhi : dst.toNat + dlen < 2 ^ 48
  shi : src.toNat + slen < 2 ^ 48
  khi : dict.toNat + klen < 2 ^ 48
  sphi : v.sp.toNat + v.up + 80 < 2 ^ 63
  splo : S + v.gap ≤ v.sp.toNat
  low : dlen = 0 ∨ 32 ≤ dst.toNat
  /-- `dst` is apart from `src` and `dict`, and the stack in use from all three. -/
  apartS : Region.Disjoint ⟨src, slen⟩ ⟨dst, dlen⟩
  apartK : Region.Disjoint ⟨dict, klen⟩ ⟨dst, dlen⟩
  stkD : v.Apart S 80 ⟨dst, dlen⟩
  stkS : v.Apart S 80 ⟨src, slen⟩
  stkK : v.Apart S 80 ⟨dict, klen⟩

/-! ### `compressBlockChunk(dst, src []byte, table *[65536]uint16, inUse *[2048]uint32, si, stop, di, anchor int) (int, int, int)` -/
/-- `inUse` may be nil, and then has no memory. -/
def useLen (use : Addr) : Nat := if use = 0 then 0 else 8192
namespace Enc
/-- They are in memory. -/
def vars (m : Mem) (dst src tab use : Addr) (dlen slen : Nat) : Vars :=
  ⟨bytes m dst dlen, bytes m src slen, nums 2 m tab 65536, if use = 0 then none else some (nums 4 m use 2048)⟩

/-- What it is given: Go's objects `dst` and `src`, the stack in use, and a `Compressor` at `c`, all apart. That has `table` at 0 and
`inUse` at 131072, and `use` is that `inUse` or nil. -/
structure Vars.At (v : Call) (dst src c use : Addr) (dlen slen : Nat) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨v.fp 0, 96⟩]
  wr : v.wr = [⟨dst, dlen⟩, ⟨c, 131072⟩, ⟨use, useLen use⟩] ++ v.frame ++ [⟨v.fp 96, 24⟩]
  args : v.word 0 = dst ∧ v.word 8 = BitVec.ofNat 64 dlen ∧ v.word 24 = src ∧ v.word 32 = BitVec.ofNat 64 slen ∧ v.word 48 = c ∧ v.word 56 = use
  use : use = 0 ∨ use = c + 131072
  /-- User addresses. -/
  low : dst.toNat + dlen < 2 ^ 48 ∧ src.toNat + slen < 2 ^ 48 ∧ c.toNat + 139264 < 2 ^ 63 ∧ v.sp.toNat + v.up + 120 < 2 ^ 63
  apart : [⟨src, slen⟩, ⟨dst, dlen⟩, ⟨c, 139264⟩, ⟨v.sp, v.up + 120⟩].Pairwise Region.Disjoint
end Enc

/-! ### `hcNext16` and `hcNext32(src *byte, hash, chain *[65536]uintW, seqs *hcSeq, from, si, low, sn, longest, depth, room int) (size, searched int)` -/
/-- The first `k` of the list in memory: position, length and offset, of 4 bytes each. -/
def seqsOf (m : Mem) (seqs : Addr) (k : Nat) : List Hc.Match := (List.range k).map fun i =>
  ⟨(m.read (seqs + BitVec.ofNat 64 (4 * (3 * i))) 4).toNat, (m.read (seqs + BitVec.ofNat 64 (4 * (3 * i + 1))) 4).toNat,
    (m.read (seqs + BitVec.ofNat 64 (4 * (3 * i + 2))) 4).toNat⟩

namespace Hc
/-- They are in memory. -/
def vars (w : Nat) (m : Mem) (src hash chain seqs : Addr) (slen room : Nat) : Vars :=
  ⟨bytes m src slen, nums w m hash 65536, nums w m chain 65536, seqsOf m seqs room⟩

/-- What they are given: Go's objects `src` and `seqs`, the stack in use, and an `hcTables` at `h`, all apart. That has `hashTable` at 0 and
`chainTable` right after it. -/
structure Vars.At (w : Nat) (v : Call) (src h seqs : Addr) (slen room : Nat) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨v.fp 0, 88⟩]
  wr : v.wr = [⟨h, w * 65536⟩, ⟨h + BitVec.ofNat 64 (w * 65536), w * 65536⟩, ⟨seqs, 12 * room⟩] ++ v.frame ++ [⟨v.fp 88, 16⟩]
  args : v.word 0 = src ∧ v.word 8 = h ∧ v.word 16 = h + BitVec.ofNat 64 (w * 65536) ∧ v.word 24 = seqs
  /-- User addresses. -/
  low : src.toNat + slen < 2 ^ 48 ∧ h.toNat + 2 * (w * 65536) < 2 ^ 63 ∧ seqs.toNat + 12 * room < 2 ^ 63 ∧ v.sp.toNat + v.up + 104 < 2 ^ 63
  apart : [⟨src, slen⟩, ⟨h, 2 * (w * 65536)⟩, ⟨seqs, 12 * room⟩, ⟨v.sp, v.up + 104⟩].Pairwise Region.Disjoint
end Hc
end Lz4
