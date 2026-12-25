import Lz4.Go.Asm
import Lz4.Go.HCEncode
/-! # The contracts of the assembly's Go declarations

go2lean assumes the contract of a function marked `//lean:trusted`. Here each such contract is proved, from the theorems of `Asm.lean` and
what is **trusted** in its place: that a Go call of the function is a run of its machine code (`decodeBlock.IsAsm`,
`compressBlockChunk.IsAsm` and `hcTables.next.IsAsm`), with Go's values in memory where `Contract.lean` and `Call.lean` say. So nobody
has to compare what the Go comments ask for and promise with what is proved of the assembly. -/
open Go2Lean Std.WP
open VG (Addr)
open Lz4 (Call bytes FPre)

namespace Lz4
/-- **Trusted**: a run of `c` from `v` ends in `t`, so `t` is all that is proved of where such a run ends. -/
def EndsIn {S I C L : Type} (M : Cpu S I C) (code : L → List (Line I C L)) (l : L) (v t : S) : Prop := ∀ Q, Runs M code Q (code l) v → Q t

/-- **Trusted**: a call of the function on either machine, from after its prologue to its `RET`. -/
inductive Decode.Ran (S : Nat) : Call → Call → Prop
  | amd64 {v t avx2 pfw} : EndsIn (AMD64.Decode.cpu S) (AMD64.Decode.vcode avx2 pfw) .L_entry v t → Ran S (AMD64.Decode.call v) (AMD64.Decode.call t)
  | arm64 {v t} : EndsIn (ARM64.Decode.cpu S) ARM64.Decode.vcode .L_entry v t → Ran S (ARM64.Decode.call v) (ARM64.Decode.call t)
inductive Fast.Ran : Call → Call → Prop
  | amd64 {v t} : EndsIn AMD64.cpu AMD64.Fast.vcode .L_entry v t → Ran (AMD64.call v) (AMD64.call t)
  | arm64 {v t} : EndsIn ARM64.cpu ARM64.Fast.vcode .L_entry v t → Ran (ARM64.call v) (ARM64.call t)
/-- `hcNext16` if `w` is 2, and `hcNext32` if it is 4. -/
inductive HC.Ran : Nat → Call → Call → Prop
  | amd64_16 {v t} : EndsIn AMD64.cpu AMD64.HC.vcode16 .L_entry v t → Ran 2 (AMD64.call v) (AMD64.call t)
  | arm64_16 {v t} : EndsIn ARM64.cpu ARM64.HC.vcode16 .L_entry v t → Ran 2 (ARM64.call v) (ARM64.call t)
  | amd64_32 {v t} : EndsIn AMD64.cpu AMD64.HC.vcode32 .L_entry v t → Ran 4 (AMD64.call v) (AMD64.call t)
  | arm64_32 {v t} : EndsIn ARM64.cpu ARM64.HC.vcode32 .L_entry v t → Ran 4 (ARM64.call v) (ARM64.call t)
end Lz4

namespace internal.lz4block
set_option maxHeartbeats 400000

/-- **Trusted**: `decodeBlock` is its machine code. -/
def decodeBlock.IsAsm : Prop := ∀ dst src dict w, dst.data.size + src.data.size + dict.data.size < 281474976710624 → ∃ S v t d s k,
  FPre S v d s k dst.data.size src.data.size dict.data.size ∧ Lz4.Decode.Ran S v t ∧
  bytes v.mem d dst.data.size = Bridge.bytes dst ∧ bytes v.mem s src.data.size = Bridge.bytes src ∧ bytes v.mem k dict.data.size = Bridge.bytes dict ∧
  ∃ dst' src' dict', decodeBlock dst src dict w = .ok ((.ofBitVec (t.word 72), dst', src', dict'), w) ∧
    bytes t.mem d dst.data.size = Bridge.bytes dst' ∧ bytes t.mem s src.data.size = Bridge.bytes src' ∧ bytes t.mem k dict.data.size = Bridge.bytes dict'

/-- **Trusted**: `compressBlockChunk` is its machine code. -/
def compressBlockChunk.IsAsm : Prop := ∀ dst src tab inUse si stop di anchor w, dst.data.size + src.data.size < 281474976710624 → tab.data.size = 65536 → (∀ u ∈ inUse, u.data.size = 2048) →
  ∃ v t d s c use, Lz4.Enc.Vars.At v d s c use dst.data.size src.data.size ∧ Lz4.Fast.Ran v t ∧
    Lz4.Enc.vars v.mem d s c use dst.data.size src.data.size = Bridge.vars dst src (some tab) inUse ∧
    v.word 64 = si.toBitVec ∧ v.word 72 = stop.toBitVec ∧ v.word 80 = di.toBitVec ∧ v.word 88 = anchor.toBitVec ∧
    ∃ dst' src' tab' inUse', compressBlockChunk dst src (some tab) inUse si stop di anchor w =
        .ok ((.ofBitVec (t.word 96), .ofBitVec (t.word 104), .ofBitVec (t.word 112), dst', src', some tab', inUse'), w) ∧
      Lz4.Enc.vars t.mem d s c use dst.data.size src.data.size = Bridge.vars dst' src' (some tab') inUse'

section
open Lz4.Hc (Match Vars)
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T]
/-- A table's entries, and all that a call of `next` works on. -/
def nats (a : Slice T) : List Nat := a.data.toList.map HcGo.entry
/-- A match as the assembly writes it, in unsigned words. -/
def word (s : hcSeq) : Match := ⟨s.pos.toUInt32.toNat, s.mLen.toUInt32.toNat, s.offset.toUInt32.toNat⟩
def hcVars (src : Slice UInt8) (t : hcTables T) (seqs : Slice hcSeq) : Vars := ⟨Bridge.bytes src, nats t.hashTable, nats t.chainTable, seqs.data.toList.map word⟩
end
/-- **Trusted**: the method `next` calls `hcNext16` if its type `T` is `uint16`, or else `hcNext32`, for entries of `W` bytes, and does what
its few lines of Go around that call say. go2lean's contract is for any `T`; Go has the method for `uint16` and `int32` only. -/
def hcTables.next.IsAsm : Prop := ∀ (T : Type) [Inhabited T] [DecidableEq T] [GoInteger T], ∃ W, (W = 4 ∨ W = 2 ∧ ∀ n, HcGo.Fits T n → n ≤ 65536) ∧
  ∀ (t : hcTables T) src seqs start si low sn longest depth w, sound (some t) start → wide (some t) src → start.toInt ≤ si.toInt → si.toInt < sn.toInt →
  sn.toInt + 14 ≤ (src.data.size : Int) → src.data.size ≤ 2147483647 → seqs.data.size ≤ 64 →
  ∃ v u s h q, Lz4.Hc.Vars.At W v s h q src.data.size seqs.data.size ∧ Lz4.HC.Ran W v u ∧
    Lz4.Hc.vars W v.mem s h (h + BitVec.ofNat 64 (W * 65536)) q src.data.size seqs.data.size = hcVars src t seqs ∧
    v.word 32 = (max start (si - 65536)).toBitVec ∧ v.word 40 = si.toBitVec ∧ v.word 48 = low.toBitVec ∧ v.word 56 = sn.toBitVec ∧
    v.word 64 = longest.toBitVec ∧ v.word 72 = depth.toBitVec ∧ v.word 80 = (seqs.len * 12).toBitVec ∧
    ∃ t' src' seqs', hcTables.next (some t) src seqs start si low sn longest depth w =
        .ok ((.ofBitVec (u.word 88) / 12, .ofBitVec (u.word 96) + 1, some t', src', seqs'), w) ∧ t'.start = t.start ∧
      Lz4.Hc.vars W u.mem s h (h + BitVec.ofNat 64 (W * 65536)) q src.data.size seqs.data.size = hcVars src' t' seqs'

theorem io_triple {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop} (h : P → ∀ w, ∃ r, x w = .ok (r, w) ∧ Q r) : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄ := by
  refine Triple.intro fun w p => ?_
  obtain ⟨r, e, q⟩ := h p w
  rw [StateT.wp_apply_eq]
  exact (Go2Lean.Std.triple_of fun _ => ⟨_, e, q⟩ : ⦃ True ⦄ x.run w ⦃ fun p => Q p.1 ⦄).le_wp trivial

theorem decodeBlock.contract (h : decodeBlock.IsAsm) : decodeBlock.spec := by
  refine fun dst src dict => io_triple fun r w => ?_
  obtain ⟨S, v, t, d, s, k, p, ran, e1, e2, e3, dst', src', dict', e, f1, f2, f3⟩ := h dst src dict w (Int.ofNat_lt.1 r)
  refine ⟨_, e, ?_⟩
  show Lz4.Block.Decoded _ _ _ _ _ _ (t.word 72).toInt
  rw [← e1, ← e2, ← e3, ← f1, ← f2, ← f3]
  cases ran with
  | amd64 n => exact n _ (Lz4.AMD64.Decode.decodeBlock_go _ _ _ _ _ _ _ _ _ _ p)
  | arm64 n => exact n _ (Lz4.ARM64.Decode.decodeBlock_go _ _ _ _ _ _ _ _ p)

theorem compressBlockChunk.contract (h : compressBlockChunk.IsAsm) : compressBlockChunk.spec := by
  refine fun dst src table inUse si stop di anchor => io_triple fun ⟨⟨⟨⟨hn, ok⟩, lt⟩, sp⟩, r⟩ w => ?_
  obtain ⟨tab, rfl⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨v, t, d, s, c, use, at_, ran, e1, a1, a2, a3, a4, dst', src', tab', inUse', e, f1⟩ := h dst src tab inUse si stop di anchor w (Int.ofNat_lt.1 r)
    (by simpa [Bridge.vars, Bridge.nums16] using ok.table) (fun u hu => by have := ok.inUse (Bridge.nums32 u) (by simpa [Bridge.vars] using ⟨u, hu, rfl⟩); simpa [Bridge.nums32] using this)
  refine ⟨_, e, Option.some_ne_none _, ?_⟩
  have b1 : si.toInt = (v.word 64).toInt := by rw [a1]; rfl
  have b2 : stop.toInt = (v.word 72).toInt := by rw [a2]; rfl
  have b3 : di.toInt = (v.word 80).toInt := by rw [a3]; rfl
  have b4 : anchor.toInt = (v.word 88).toInt := by rw [a4]; rfl
  have sp : stop.toInt + 14 ≤ src.data.size := sp
  rw [b1, b3, b4, ← e1] at ok; rw [b1, b2] at lt; rw [b2] at sp
  show (Bridge.vars dst src (some tab) inUse).Chunk (Bridge.vars dst' src' (some tab') inUse') stop.toInt (t.word 96).toInt (t.word 104).toInt (t.word 112).toInt
  rw [← e1, ← f1, b2]
  cases ran with
  | amd64 n => exact n _ (Lz4.AMD64.Fast.compress_go _ _ _ _ _ _ _ at_ ok lt sp)
  | arm64 n => exact n _ (Lz4.ARM64.Fast.compress_go _ _ _ _ _ _ _ at_ ok lt sp)

/-! ### `next` -/
section
open Bridge (bytes_len)
open Lz4.Hc (Match Matches Tabs Found Vars)
open HcGo (entry tabs)
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T]
theorem small32 {x : Int32} (h : x.toUInt32.toNat < 2147483648) : x.toInt = x.toUInt32.toNat := by
  show x.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  have : x.toBitVec.toNat = x.toUInt32.toNat := rfl
  rw [ite_eq_left (by omega)]; rfl

variable {src src' : Slice UInt8} {t t' : hcTables T} {seqs seqs' : Slice hcSeq} {start si low sn longest depth : Int64}
omit [DecidableEq T] in
theorem nats_getD {a : Slice T} (z : a.data.size = 65536) {h : Nat} (l : h < 65536) : (nats a).getD h 0 = entry a.data[h]! := by
  simp [nats, z, l]
/-- Entries that no table has do not matter. -/
theorem tabs_ok {S : Nat → Prop} {lim : Nat} (a : t.hashTable.data.size = 65536) (b : t.chainTable.data.size = 65536) :
    Tabs.Ok (hcVars src t seqs).tabs S lim ↔ Tabs.Ok (tabs t.hashTable t.chainTable) S lim := by
  have e : ∀ h, h < 65536 → (hcVars src t seqs).tabs.hash h = (tabs t.hashTable t.chainTable).hash h := fun h l => nats_getD a l
  have f : ∀ p, (hcVars src t seqs).tabs.chain (p % 65536) = (tabs t.hashTable t.chainTable).chain (p % 65536) := fun p => nats_getD b (by omega)
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨h1, fun h l => by rw [← e h l]; exact h2 h l, fun p s l => by rw [← f p]; exact h3 p s l⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨h1, fun h l => by rw [e h l]; exact h2 h l, fun p s l => by rw [f p]; exact h3 p s l⟩

/-- `next` asks for what the assembly asks for, with `from = max(from, si-winSize)`. -/
theorem next_pre {w : Nat} (hw : (src.data.size : Int) ≤ if w = 2 then 65536 else 2147483647) (h : sound (some t) start) (h1 : start.toInt ≤ si.toInt) (h2 : 0 ≤ low.toInt)
    (h3 : low.toInt ≤ si.toInt) (h4 : si.toInt < sn.toInt) (h5 : sn.toInt + 14 ≤ src.data.size) (h7 : 3 ≤ longest.toInt)
    (h8 : low.toInt + longest.toInt + 5 ≤ src.data.size) (h9 : 1 ≤ depth.toInt) (h10 : 1 ≤ (seqs.data.size : Int)) (h11 : longest.toInt ≠ 3 → (seqs.data.size : Int) = 1) :
    (hcVars src t seqs).Ok w (max start.toInt (si.toInt - 65536)) si.toInt low.toInt sn.toInt longest.toInt depth.toInt (12 * seqs.data.size) := by
  obtain ⟨_, _, a, b, h0, S, o⟩ := h
  have L : (hcVars src t seqs).src.length = src.data.size := bytes_len src
  have M : (hcVars src t seqs).seqs.length = seqs.data.size := by simp [hcVars]
  refine ⟨by rw [L]; split at hw <;> split <;> omega, by rw [L]; exact h5, ⟨S, (tabs_ok a b).2 (Lz4.Hc.Tabs.Ok.mono o (by omega))⟩, by omega, by omega, h2, h3, h4, h7, by rw [L]; exact h8, h9,
    by rw [M], by rw [M]; omega, fun h => by rw [M]; have := h11 h; omega⟩

theorem matches_ok {src : List Lz4.Block.Byte} {l a e} (h : Matches src a l e) : ∀ m ∈ l, m.Ok src := by
  induction h with
  | nil => intro m h; cases h
  | cons _ o _ ih => intro m h; cases h with | head => exact o | tail _ h => exact ih m h
theorem word_eq {s : hcSeq} (o : (word s).Ok (Bridge.bytes src)) (h : (src.data.size : Int) ≤ 2147483647) : HcGo.Pos (triple s) ∧ HcGo.M (triple s) = word s := by
  have h1 : 4 ≤ s.mLen.toUInt32.toNat := o.len
  have h2 : s.offset.toUInt32.toNat ≤ 65535 := o.off2
  have h3 : s.pos.toUInt32.toNat + s.mLen.toUInt32.toNat + 5 ≤ (Bridge.bytes src).length := o.end_
  rw [bytes_len] at h3
  have e1 := small32 (x := s.pos) (by omega)
  have e2 := small32 (x := s.mLen) (by omega)
  have e3 := small32 (x := s.offset) (by omega)
  refine ⟨⟨by show 0 ≤ s.pos.toInt; omega, by show 0 ≤ s.mLen.toInt; omega, by show 0 ≤ s.offset.toInt; omega⟩, ?_⟩
  show (⟨s.pos.toInt.toNat, s.mLen.toInt.toNat, s.offset.toInt.toNat⟩ : Match) = ⟨_, _, _⟩
  rw [e1, e2, e3]; rfl
/-- And it returns what its contract says: `size/12` matches, and `searched+1`. -/
theorem next_post {size searched : Int} (h : sound (some t) start) (h0 : t'.start = t.start) (h6 : (src.data.size : Int) ≤ 2147483647) (h1 : start.toInt ≤ si.toInt)
    (h3 : 0 ≤ longest.toInt) (N : (hcVars src t seqs).Next (hcVars src' t' seqs') si.toInt low.toInt sn.toInt longest.toInt size searched)
    {n nxt : Int64} (e : n.toInt = size / 12) (e' : nxt.toInt = searched + 1) :
    sound (some t') nxt ∧ start.toInt < nxt.toInt ∧ si.toInt < nxt.toInt ∧ nxt.toInt ≤ sn.toInt ∧ (longest.toInt ≠ 3 → nxt.toInt = si.toInt + 1) ∧
      same src' src ∧ seqs'.data.size = seqs.data.size ∧ 0 ≤ n.toInt ∧ n.toInt ≤ seqs.data.size ∧ finds src' seqs' n low longest nxt := by
  obtain ⟨_, z0, a, b, hs, _⟩ := h
  obtain ⟨s1, s2, s3, s4, s5, k, kl, rfl, F⟩ := N
  have s1 : Bridge.bytes src' = Bridge.bytes src := s1
  have s2 : t'.hashTable.data.size = 65536 := by simpa [hcVars, nats, show t.hashTable.data.size = 65536 from a] using s2
  have s3 : t'.chainTable.data.size = 65536 := by simpa [hcVars, nats, show t.chainTable.data.size = 65536 from b] using s3
  have s4 : seqs'.data.size = seqs.data.size := by simpa [hcVars] using s4
  obtain ⟨g1, g2, g3, ⟨S, g4⟩, g5, g6, z, g7, g8⟩ := F
  dsimp only at g1 g2 g3 g4 g5 g6 g7 g8
  rw [tabs_ok s2 s3] at g4
  have M : (hcVars src t seqs).seqs.length = seqs.data.size := by simp [hcVars]
  rw [M] at kl g8
  have F0 : (hcVars src t seqs).src = Bridge.bytes src := rfl
  rw [F0] at g7
  have E : n.toInt.toNat = k := by omega
  have W : (hcVars src' t' seqs').seqs.take k = (seqs'.data.toList.take k).map word := by simp only [hcVars, List.map_take]
  rw [W] at g6 g7 g8
  have O : ∀ s ∈ seqs'.data.toList.take k, HcGo.Pos (triple s) ∧ HcGo.M (triple s) = word s := fun s h => word_eq (matches_ok g7 _ (List.mem_map_of_mem h)) h6
  have L : (seqs'.data.toList.map triple).take k = (seqs'.data.toList.take k).map triple := by rw [List.map_take]
  have R : ((seqs'.data.toList.take k).map triple).map HcGo.M = (seqs'.data.toList.take k).map word := by
    rw [List.map_map]; exact List.map_congr_left fun s h => (O s h).2
  refine ⟨⟨Option.some_ne_none _, h0.trans z0, s2, s3, by omega, S, ?_⟩, by omega, by omega, by omega, fun h => by have := g3 (by omega); omega, Bridge.bytes_inj s1, s4, by omega, by omega, ?_⟩
  · show Tabs.Ok _ S nxt.toInt.toNat
    rw [show nxt.toInt.toNat = searched.toNat + 1 by omega]; exact g4
  · show HcGo.Finds (Bridge.bytes src') ((seqs'.data.toList.map triple).take n.toInt.toNat) seqs'.data.size low.toInt longest.toInt nxt.toInt
    rw [E, L, s1]
    refine ⟨fun m hm => ?_, z, by rw [R]; exact g7, fun h => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
      have ⟨p, q⟩ := O s hs
      have ⟨r1, r2⟩ := g6 _ (List.mem_map_of_mem hs)
      rw [q]; exact ⟨p, r1, by omega⟩
    · have := g8 (by rw [List.length_map] at h ⊢; omega)
      omega
end

theorem size_le {T : Type} [GoInteger T] {n W : Nat} (h : W = 4 ∨ W = 2 ∧ ∀ n, HcGo.Fits T n → n ≤ 65536) (f : HcGo.Fits T n) (l : (n : Int) ≤ 2147483647) :
    (n : Int) ≤ if W = 2 then 65536 else 2147483647 := by
  rcases h with rfl | ⟨rfl, h⟩
  · simpa using l
  · simpa using Int.ofNat_le.2 (h n f)
theorem max64 {a b : Int64} (h : -2 ^ 63 ≤ b.toInt - 65536) : (max a (b - 65536)).toInt = max a.toInt (b.toInt - 65536) := by
  have e : (b - 65536).toInt = b.toInt - 65536 := sub64 h (by have := b.toInt_lt; show b.toInt - 65536 < _; omega)
  rw [← e]
  rcases Std.max_eq_or (a := a) (b := b - 65536) with m | m
  · have l : b - 65536 ≤ max a (b - 65536) := Std.right_le_max
    rw [m] at l ⊢; have := le64.1 l; omega
  · have l : a ≤ max a (b - 65536) := Std.left_le_max
    rw [m] at l ⊢; have := le64.1 l; omega
theorem room64 {s : Slice hcSeq} (h : (s.data.size : Int) < 2 ^ 48) : (s.len * 12).toInt = 12 * (s.data.size : Int) := by
  rw [Int64.toInt_mul, Slice.toInt_len]
  show ((s.data.size : Int) * 12).bmod (2 ^ 64) = _
  rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem succ {x : BitVec 64} (h : 0 ≤ x.toInt) (h' : x.toInt + 1 < 2 ^ 63) : (Int64.ofBitVec x + 1).toInt = x.toInt + 1 :=
  add64 (a := .ofBitVec x) (b := 1) (Int.le_trans (by decide) (Int.add_nonneg h (by decide))) h'
theorem div12 {x : BitVec 64} (h : 0 ≤ x.toInt) : (Int64.ofBitVec x / 12).toInt = x.toInt / 12 := by
  rw [Int64.toInt_div_of_ne_right _ _ (by decide)]
  exact Int.tdiv_eq_ediv_of_nonneg h

theorem hcTables.next.contract (h : hcTables.next.IsAsm) : hcTables.next.spec := by
  intro T _ _ _ t src seqs start si low sn longest depth
  refine io_triple fun ⟨⟨⟨⟨⟨⟨⟨⟨so, wi⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, r2⟩, h11⟩ w => ?_
  obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 so.1
  have h5 : sn.toInt + 14 ≤ (src.data.size : Int) := h5
  have h6 : (src.data.size : Int) ≤ 2147483647 := h6
  have h8 : low.toInt + longest.toInt + 5 ≤ (src.data.size : Int) := h8
  have h10 : 1 ≤ (seqs.data.size : Int) := h10
  have h11 : longest.toInt ≠ 3 → (seqs.data.size : Int) = 1 := h11
  have r2 : (seqs.data.size : Int) ≤ 64 := r2
  obtain ⟨W, fits, h⟩ := h T
  obtain ⟨v, u, s, k, q, at_, ran, e1, a1, a2, a3, a4, a5, a6, a7, t', src', seqs', e, e0, f1⟩ := h t src seqs start si low sn longest depth w
    so wi h1 h4 h5 (Int.ofNat_le.1 h6) (Int.ofNat_le.1 r2)
  refine ⟨_, e, ?_⟩
  have ok := next_pre (w := W) (size_le fits wi h6) so h1 h2 h3 h4 h5 h7 h8 h9 h10 h11
  have b0 : max start.toInt (si.toInt - 65536) = (v.word 32).toInt := by rw [a1]; exact (max64 (by omega)).symm
  have b1 : si.toInt = (v.word 40).toInt := by rw [a2]; rfl
  have b2 : low.toInt = (v.word 48).toInt := by rw [a3]; rfl
  have b3 : sn.toInt = (v.word 56).toInt := by rw [a4]; rfl
  have b4 : longest.toInt = (v.word 64).toInt := by rw [a5]; rfl
  have b5 : depth.toInt = (v.word 72).toInt := by rw [a6]; rfl
  have b6 : 12 * (seqs.data.size : Int) = (v.word 80).toInt := by rw [a7]; exact (room64 (by omega)).symm
  rw [b0, b1, b2, b3, b4, b5, b6, ← e1] at ok
  have N : (hcVars src t seqs).Next (hcVars src' t' seqs') si.toInt low.toInt sn.toInt longest.toInt (u.word 88).toInt (u.word 96).toInt := by
    rw [← e1, ← f1, b1, b2, b3, b4]
    cases ran with
    | amd64_16 n => exact n _ (Lz4.AMD64.HC.hcNext16_go _ _ _ _ _ _ at_ ok)
    | arm64_16 n => exact n _ (Lz4.ARM64.HC.hcNext16_go _ _ _ _ _ _ at_ ok)
    | amd64_32 n => exact n _ (Lz4.AMD64.HC.hcNext32_go _ _ _ _ _ _ at_ ok)
    | arm64_32 n => exact n _ (Lz4.ARM64.HC.hcNext32_go _ _ _ _ _ _ at_ ok)
  have lt : (u.word 96).toInt < sn.toInt := by
    obtain ⟨_, _, _, _, z, k, _, _, F⟩ := N; have := F.lt; dsimp only at this; omega
  have z : 0 ≤ (u.word 88).toInt := by obtain ⟨_, _, _, _, _, k, _, e, _⟩ := N; omega
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := next_post so e0 h6 h1 (by omega) N (div12 z) (succ N.searched0 (by have := sn.toInt_lt; omega))
  exact ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, ⟨⟨⟨p6, congrArg Nat.cast p7⟩, p8⟩, by show _ ≤ (seqs'.data.size : Int); omega⟩, p10⟩
end internal.lz4block

#print axioms internal.lz4block.decodeBlock.contract
#print axioms internal.lz4block.compressBlockChunk.contract
#print axioms internal.lz4block.hcTables.next.contract
