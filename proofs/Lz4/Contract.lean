import Lz4.Spec.Block
import Lz4.Spec.HC
import VerifiedGarbage.TCB.Mem
/-! **Trusted**: what each function is given, and what it promises. This is the same for amd64 and arm64, whose
`Vg.lean` say what `Call` is there. All of these are states at the first instruction after Go's prologue, and at `RET`, or on arm64
the epilogue. -/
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

/-! ### `decodeBlock(dst, src, dict []byte) int` -/
/-- What it is given. `S` bytes of stack are free for `memmove`. -/
structure FPre (S : Nat) (v : Call) (dst src dict : Addr) (dlen slen klen : Nat) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨dict, klen⟩, ⟨v.fp 0, 72⟩]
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

/-- What it promises. -/
structure FDone (S : Nat) (v t : Call) (dst src dict : Addr) (dlen slen klen : Nat) : Prop where
  /-- The result, and `dst` up to it, are what the format says. -/
  result : match Block.decode (bytes v.mem dict klen) dlen (bytes v.mem src slen) with
    | some out => t.word 72 = BitVec.ofNat 64 out.length ∧ out.length ≤ dlen ∧ bytes t.mem dst out.length = out
    | none => t.word 72 = -1
  keeps : v.Keeps S t

/-! ### `compressBlockChunk(dst, src []byte, table *[65536]uint16, inUse *[2048]uint32, si, stop, di, anchor int) (int, int, int)` -/
/-- `inUse` may be nil, and then has no memory. -/
def useLen (use : Addr) : Nat := if use = 0 then 0 else 8192
/-- The state of the compressor as memory holds it: `dst[:di]`, `si`, `anchor`, and the table at `tab` and `use`. If `inUse` is nil, all of
the table is in use. -/
def stOf (m : Mem) (dst tab use : Addr) (si di anchor : Nat) : Enc.State where
  out := bytes m dst di
  si := si
  anchor := anchor
  t := { pos := fun h => (m.readW (tab + BitVec.ofNat 64 (2 * h)) 16).toNat
         used := fun h => decide (use = 0) || (m.readW (use + BitVec.ofNat 64 (4 * (h / 32))) 32).toNat.testBit (h % 32) }

/-- What it is given. -/
structure EPre (v : Call) (dst src tab use : Addr) (dlen slen si stop di anchor : Nat) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨v.fp 0, 96⟩]
  wr : v.wr = [⟨dst, dlen⟩, ⟨tab, 131072⟩, ⟨use, useLen use⟩] ++ v.frame ++ [⟨v.fp 96, 24⟩]
  a0 : v.word 0 = dst
  a8 : v.word 8 = BitVec.ofNat 64 dlen
  a24 : v.word 24 = src
  a32 : v.word 32 = BitVec.ofNat 64 slen
  a48 : v.word 48 = tab
  a56 : v.word 56 = use
  a64 : v.word 64 = BitVec.ofNat 64 si
  a72 : v.word 72 = BitVec.ofNat 64 stop
  a80 : v.word 80 = BitVec.ofNat 64 di
  a88 : v.word 88 = BitVec.ofNat 64 anchor
  /-- What `ChunkOk` assumes. -/
  inv : Enc.Inv (bytes v.mem src slen) dlen (stOf v.mem dst tab use si di anchor)
  lt : si < stop
  stop' : stop + 14 ≤ slen
  /-- User addresses. -/
  dhi : dst.toNat + dlen < 2 ^ 48
  shi : src.toNat + slen < 2 ^ 48
  thi : tab.toNat + 131072 < 2 ^ 63
  uhi : use.toNat + useLen use < 2 ^ 63
  sphi : v.sp.toNat + v.up + 120 < 2 ^ 63
  /-- `dst`, `src`, the tables and the stack in use are all apart. -/
  ds : Region.Disjoint ⟨src, slen⟩ ⟨dst, dlen⟩
  dt : Region.Disjoint ⟨tab, 131072⟩ ⟨dst, dlen⟩
  du : Region.Disjoint ⟨use, useLen use⟩ ⟨dst, dlen⟩
  st : Region.Disjoint ⟨tab, 131072⟩ ⟨src, slen⟩
  su : Region.Disjoint ⟨use, useLen use⟩ ⟨src, slen⟩
  tu : Region.Disjoint ⟨tab, 131072⟩ ⟨use, useLen use⟩
  kd : Region.Disjoint ⟨v.sp, v.up + 120⟩ ⟨dst, dlen⟩
  ks : Region.Disjoint ⟨v.sp, v.up + 120⟩ ⟨src, slen⟩
  kt : Region.Disjoint ⟨v.sp, v.up + 120⟩ ⟨tab, 131072⟩
  ku : Region.Disjoint ⟨v.sp, v.up + 120⟩ ⟨use, useLen use⟩

/-- What the three results say: -1 for the new `di` is `none`. -/
def resOf (t : Call) (dst tab use : Addr) : Option Enc.State :=
  if t.word 104 = -1 then none else some (stOf t.mem dst tab use (t.word 96).toNat (t.word 104).toNat (t.word 112).toNat)

/-- What it promises. -/
structure EDone (v t : Call) (dst src tab use : Addr) (dlen slen stop : Nat) : Prop where
  /-- As in `Enc.ChunkOk`. -/
  result : match resOf t dst tab use with
    | some s' => Enc.Inv (bytes v.mem src slen) dlen s' ∧ stop ≤ s'.si ∧ s'.si ≤ 2 * slen
    | none => dlen < Enc.bound slen
  keeps : v.Keeps 0 t

/-! ### `hcNext16` and `hcNext32(src *byte, hash, chain *[65536]uintW, seqs *[64]hcSeq, from, si, anchor, sn, depth, runAt int) (int, int)` -/
open Hc (Match Matches Tabs lim) in
/-- What a call has to have done, as in `NextOk`: the matches `ml`, where it stopped, and the tables. -/
def Meets (src : List (BitVec 8)) (si anchor sn : Nat) (runAt : Int) (ml : List Match) (pos : Nat) (t : Tabs) : Prop :=
  ∃ e, ml.length ≤ 64 ∧ Matches src anchor ml e ∧ e ≤ pos ∧ si ≤ pos ∧ (ml ≠ [] → si < pos) ∧ pos ≤ 2 * src.length ∧
    (sn ≤ pos ∨ (ml.length = 64 ∧ pos = e) ∨ (ml.length < 64 ∧ (pos : Int) ≠ runAt)) ∧
    (pos < sn → ∃ S, t.Ok S (lim ml pos))

/-- The tables in memory, with entries of `w` bytes. -/
def tabsOf (w : Nat) (m : Mem) (hash chain : Addr) : Hc.Tabs where
  hash h := (m.read (hash + BitVec.ofNat 64 (w * h)) w).toNat
  chain p := (m.read (chain + BitVec.ofNat 64 (w * p)) w).toNat
/-- The first `k` of the list in memory: position, length and offset, of 4 bytes each. -/
def seqsOf (m : Mem) (seqs : Addr) (k : Nat) : List Hc.Match := (List.range k).map fun i =>
  ⟨(m.read (seqs + BitVec.ofNat 64 (4 * (3 * i))) 4).toNat, (m.read (seqs + BitVec.ofNat 64 (4 * (3 * i + 1))) 4).toNat,
    (m.read (seqs + BitVec.ofNat 64 (4 * (3 * i + 2))) 4).toNat⟩

/-- What `hcNext16` (`w` is 2) or `hcNext32` (`w` is 4) is given. `start` is its argument `from`. -/
structure HPre (w : Nat) (v : Call) (src hash chain seqs : Addr) (slen start si anchor sn depth : Nat) (runAt : BitVec 64) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨v.fp 0, 80⟩]
  wr : v.wr = [⟨hash, w * 65536⟩, ⟨chain, w * 65536⟩, ⟨seqs, 768⟩] ++ v.frame ++ [⟨v.fp 80, 16⟩]
  a0 : v.word 0 = src
  a8 : v.word 8 = hash
  a16 : v.word 16 = chain
  a24 : v.word 24 = seqs
  a32 : v.word 32 = BitVec.ofNat 64 start
  a40 : v.word 40 = BitVec.ofNat 64 si
  a48 : v.word 48 = BitVec.ofNat 64 anchor
  a56 : v.word 56 = BitVec.ofNat 64 sn
  a64 : v.word 64 = BitVec.ofNat 64 depth
  a72 : v.word 72 = runAt
  /-- What `NextOk` assumes. -/
  max : slen ≤ if w = 2 then 65536 else 2147483647
  sn' : sn + 14 ≤ slen
  tabs : ∃ S, (tabsOf w v.mem hash chain).Ok S start
  st : start ≤ si
  an : anchor ≤ si
  si' : si ≤ 2 * slen
  d1 : 1 ≤ depth
  /-- `depth` is a Go `int`. -/
  d2 : depth < 2 ^ 63
  /-- User addresses. -/
  shi : src.toNat + slen < 2 ^ 48
  hhi : hash.toNat + w * 65536 < 2 ^ 63
  chi : chain.toNat + w * 65536 < 2 ^ 63
  qhi : seqs.toNat + 768 < 2 ^ 63
  sphi : v.sp.toNat + v.up + 96 < 2 ^ 63
  /-- `src`, the tables, the list and the stack in use are all apart. -/
  hs : Region.Disjoint ⟨hash, w * 65536⟩ ⟨src, slen⟩
  cs : Region.Disjoint ⟨chain, w * 65536⟩ ⟨src, slen⟩
  qs : Region.Disjoint ⟨seqs, 768⟩ ⟨src, slen⟩
  hc : Region.Disjoint ⟨hash, w * 65536⟩ ⟨chain, w * 65536⟩
  hq : Region.Disjoint ⟨hash, w * 65536⟩ ⟨seqs, 768⟩
  cq : Region.Disjoint ⟨chain, w * 65536⟩ ⟨seqs, 768⟩
  ks : Region.Disjoint ⟨v.sp, v.up + 96⟩ ⟨src, slen⟩
  kh : Region.Disjoint ⟨v.sp, v.up + 96⟩ ⟨hash, w * 65536⟩
  kc : Region.Disjoint ⟨v.sp, v.up + 96⟩ ⟨chain, w * 65536⟩
  kq : Region.Disjoint ⟨v.sp, v.up + 96⟩ ⟨seqs, 768⟩

/-- What it promises. -/
structure HDone (w : Nat) (v t : Call) (src hash chain seqs : Addr) (slen si anchor sn : Nat) (runAt : BitVec 64) : Prop where
  /-- The first result is the size of `k` matches, and the second is where it stopped. -/
  result : ∃ k, t.word 80 = BitVec.ofNat 64 (12 * k) ∧
    Meets (bytes v.mem src slen) si anchor sn runAt.toInt (seqsOf t.mem seqs k) (t.word 88).toNat (tabsOf w t.mem hash chain)
  keeps : v.Keeps 0 t
end Lz4
