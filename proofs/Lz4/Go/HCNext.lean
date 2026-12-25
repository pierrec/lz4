import Lz4.Go.Common
/-! # `next`

It keeps its contract if `hcNext16` and `hcNext32` keep theirs. -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option experimental.vcgen true
def triple (s : hcSeq) : Int × Int × Int := (s.pos.toInt, s.mLen.toInt, s.offset.toInt)
/-- What a call works on: `Hc.Vars`. -/
abbrev hcVars {T : Type} [GoInteger T] (src : Slice UInt8) (hash chain : Slice T) (seqs : Slice hcSeq) : Lz4.Hc.Vars :=
  HcGo.vars src (some hash) (some chain) (seqs.data.toList.map triple)
section
open Bridge (bytes_len)
open Lz4.Hc (Match Matches Tabs Found)
open HcGo (entry tabs word)
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T]
variable {src src' : Slice UInt8} {t : hcTables T} {hash chain hash' chain' : Slice T} {seqs seqs' : Slice hcSeq} {start si low sn longest depth size searched : Int64}
omit [DecidableEq T] in
theorem entries_getD {a : Slice T} (z : a.data.size = 65536) {h : Nat} (l : h < 65536) : (a.data.toList.map entry).getD h 0 = entry a.data[h]! := by
  simp [z, l]
omit [DecidableEq T] in
/-- Entries that no table has do not matter. -/
theorem tabs_ok {S : Nat → Prop} {lim : Nat} (a : hash.data.size = 65536) (b : chain.data.size = 65536) :
    Tabs.Ok (hcVars src hash chain seqs).tabs S lim ↔ Tabs.Ok (tabs hash chain) S lim := by
  have e : ∀ h, h < 65536 → (hcVars src hash chain seqs).tabs.hash h = (tabs hash chain).hash h := fun h l => entries_getD a l
  have f : ∀ p, (hcVars src hash chain seqs).tabs.chain (p % 65536) = (tabs hash chain).chain (p % 65536) := fun p => entries_getD b (by omega)
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨h1, fun h l => by rw [← e h l]; exact h2 h l, fun p s l => by rw [← f p]; exact h3 p s l⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨h1, fun h l => by rw [e h l]; exact h2 h l, fun p s l => by rw [f p]; exact h3 p s l⟩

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
theorem div12 {x : Int64} (h : 0 ≤ x.toInt) : (x / 12).toInt = x.toInt / 12 := by
  rw [Int64.toInt_div_of_ne_right _ _ (by decide)]
  exact Int.tdiv_eq_ediv_of_nonneg h

omit [DecidableEq T] in
theorem tabs_hashed {l : List Lz4.Block.Byte} (a : hash.data.size = 65536) : (hcVars src hash chain seqs).tabs.Hashed l ↔ (tabs hash chain).Hashed l := by
  have e : ∀ h, h < 65536 → (hcVars src hash chain seqs).tabs.hash h = (tabs hash chain).hash h := fun h l => entries_getD a l
  exact ⟨fun o h l => e h l ▸ o h l, fun o h l => (e h l).symm ▸ o h l⟩
/-- `next` gives the assembly what it asks for, with `max(from, si-winSize)`. -/
theorem next_pre {w : Int64} (hw : (src.data.size : Int) ≤ if w.toInt.toNat = 2 then 65536 else 2147483647) (h : sound (some t) src start) (h1 : start.toInt ≤ si.toInt)
    (h2 : 0 ≤ low.toInt) (h3 : low.toInt ≤ si.toInt) (h4 : si.toInt < sn.toInt) (h5 : sn.toInt + 14 ≤ src.data.size) (h7 : 3 ≤ longest.toInt)
    (h8 : low.toInt + longest.toInt + 5 ≤ src.data.size) (h9 : 1 ≤ depth.toInt) (h10 : 1 ≤ (seqs.data.size : Int)) (r : (seqs.data.size : Int) ≤ 64)
    (h11 : longest.toInt ≠ 3 → (seqs.data.size : Int) = 1) :
    asks w src (some t.hashTable) (some t.chainTable) seqs (max start (si - 65536)) si low sn longest depth (seqs.len * 12) := by
  obtain ⟨_, _, a, b, h0, _, S, o⟩ := h
  refine ⟨⟨_, _, rfl, rfl, a, b⟩, ?_⟩
  rw [max64 (by omega), room64 (by omega)]
  have L : (hcVars src t.hashTable t.chainTable seqs).src.length = src.data.size := bytes_len src
  have M : (hcVars src t.hashTable t.chainTable seqs).seqs.length = seqs.data.size := by simp [HcGo.vars]
  show (hcVars src t.hashTable t.chainTable seqs).Ok _ _ _ _ _ _ _ _
  refine ⟨by rw [L]; split at hw <;> split <;> omega, by rw [L]; exact h5, ⟨S, (tabs_ok a b).2 (Lz4.Hc.Tabs.Ok.mono o (by omega))⟩, by omega, by omega, h2, h3, h4, h7, by rw [L]; exact h8, h9,
    by rw [M], by rw [M]; omega, fun h => by rw [M]; have := h11 h; omega⟩

theorem matches_ok {src : List Lz4.Block.Byte} {l a e} (h : Matches src a l e) : ∀ m ∈ l, m.Ok src := by
  induction h with
  | nil => intro m h; cases h
  | cons _ o _ ih => intro m h; cases h with | head => exact o | tail _ h => exact ih m h
theorem small32 {x : Int32} (h : (x.toInt % 4294967296).toNat < 2147483648) : x.toInt = (x.toInt % 4294967296).toNat := by
  have := x.toInt_lt; have := x.le_toInt; omega
theorem word_eq {s : hcSeq} (o : (word (triple s)).Ok (Bridge.bytes src)) (h : (src.data.size : Int) ≤ 2147483647) : HcGo.Pos (triple s) ∧ HcGo.M (triple s) = word (triple s) := by
  have h1 : 4 ≤ (s.mLen.toInt % 4294967296).toNat := o.len
  have h2 : (s.offset.toInt % 4294967296).toNat ≤ 65535 := o.off2
  have h3 : (s.pos.toInt % 4294967296).toNat + (s.mLen.toInt % 4294967296).toNat + 5 ≤ (Bridge.bytes src).length := o.end_
  rw [bytes_len] at h3
  have e1 := small32 (x := s.pos) (by omega)
  have e2 := small32 (x := s.mLen) (by omega)
  have e3 := small32 (x := s.offset) (by omega)
  refine ⟨⟨by show 0 ≤ s.pos.toInt; omega, by show 0 ≤ s.mLen.toInt; omega, by show 0 ≤ s.offset.toInt; omega⟩, ?_⟩
  have f1 : s.pos.toInt.toNat = (s.pos.toInt % 4294967296).toNat := by omega
  have f2 : s.mLen.toInt.toNat = (s.mLen.toInt % 4294967296).toNat := by omega
  have f3 : s.offset.toInt.toNat = (s.offset.toInt % 4294967296).toNat := by omega
  show (⟨s.pos.toInt.toNat, s.mLen.toInt.toNat, s.offset.toInt.toNat⟩ : Match) = ⟨(s.pos.toInt % 4294967296).toNat, (s.mLen.toInt % 4294967296).toNat, (s.offset.toInt % 4294967296).toNat⟩
  rw [f1, f2, f3]

/-- What `next` promises, once it has divided `size` by 12 and added 1 to `searched`. -/
theorem next_post (h : sound (some t) src start) (h6 : (src.data.size : Int) ≤ 2147483647) (h1 : start.toInt ≤ si.toInt) (h4 : sn.toInt + 14 ≤ src.data.size)
    (h3 : 3 ≤ longest.toInt) {hash chain : Option (Slice T)}
    (N : gives src (some t.hashTable) (some t.chainTable) seqs src' hash chain seqs' si low sn longest size searched) :
    sound (some { t with hashTable := hash.getD default, chainTable := chain.getD default }) src' (searched + 1) ∧ start.toInt < (searched + 1).toInt ∧ si.toInt < (searched + 1).toInt ∧
      (searched + 1).toInt ≤ sn.toInt ∧ (longest.toInt ≠ 3 → (searched + 1).toInt = (si.toInt + 1)) ∧
      same src' src ∧ (seqs'.data.size : Int) = seqs.data.size ∧ 0 ≤ (size / 12).toInt ∧ (size / 12).toInt ≤ (seqs'.data.size : Int) ∧ finds src' seqs' (size / 12) low longest (searched + 1) := by
  obtain ⟨_, z0, a, b, hs, H, _⟩ := h
  obtain ⟨⟨hash', chain', rfl, rfl, s2, s3⟩, N⟩ := N
  have N : (hcVars src t.hashTable t.chainTable seqs).Next (hcVars src' hash' chain' seqs') _ _ _ _ _ _ := N
  obtain ⟨s1, _, _, s4, s5, k, kl, e, F⟩ := N
  have s1 : Bridge.bytes src' = Bridge.bytes src := s1
  have s4 : seqs'.data.size = seqs.data.size := by simpa [HcGo.vars] using s4
  obtain ⟨g1, g2, g3, ⟨S, g4⟩, gh, g5, g6, z, g7, g8⟩ := F
  dsimp only at g1 g2 g3 g4 g5 g6 g7 g8
  rw [tabs_ok s2 s3] at g4
  have gh := (tabs_hashed s2).1 (gh ((tabs_hashed a).2 H))
  have e1 : (searched + 1).toInt = searched.toInt + 1 := add64 (b := 1) (by show _ ≤ searched.toInt + 1; omega) (by show searched.toInt + 1 < _; omega)
  have e2 : (size / 12).toInt = k := by rw [div12 (by omega), e]; omega
  have M : (hcVars src t.hashTable t.chainTable seqs).seqs.length = seqs.data.size := by simp [HcGo.vars]
  rw [M] at kl g8
  have F0 : (hcVars src t.hashTable t.chainTable seqs).src = Bridge.bytes src := rfl
  rw [F0] at g7
  have W : (hcVars src' hash' chain' seqs').seqs.take k = ((seqs'.data.toList.take k).map triple).map word := by simp only [HcGo.vars, List.map_take]
  rw [W] at g6 g7 g8
  have O : ∀ m ∈ (seqs'.data.toList.take k).map triple, HcGo.Pos m ∧ HcGo.M m = word m := fun m h => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 h; exact word_eq (matches_ok g7 _ (List.mem_map_of_mem h)) h6
  have R : ((seqs'.data.toList.take k).map triple).map HcGo.M = ((seqs'.data.toList.take k).map triple).map word := List.map_congr_left fun m h => (O m h).2
  rw [e1, e2]
  refine ⟨⟨Option.some_ne_none _, z0, s2, s3, by omega, s1 ▸ gh, S, ?_⟩, by omega, by omega, by omega, fun h => by have := g3 (by omega); omega, Bridge.bytes_inj s1, by rw [s4], by omega, by omega, ?_⟩
  · show Tabs.Ok _ S (searched + 1).toInt.toNat
    rw [show (searched + 1).toInt.toNat = searched.toInt.toNat + 1 by omega]; exact g4
  · show HcGo.Finds (Bridge.bytes src') ((seqs'.data.toList.map triple).take (size / 12).toInt.toNat) seqs'.data.size low.toInt longest.toInt (searched + 1).toInt
    rw [show (size / 12).toInt.toNat = k by omega, ← List.map_take, s1, e1]
    refine ⟨fun m hm => ?_, z, by rw [R]; exact g7, fun h => ?_⟩
    · have ⟨p, q⟩ := O m hm
      have ⟨r1, r2⟩ := g6 _ (List.mem_map_of_mem hm)
      rw [q]; exact ⟨p, r1, by omega⟩
    · have := g8 (by rw [List.length_map]; omega)
      omega
end
theorem fits16 {n : Nat} (h : HcGo.Fits UInt16 n) : (n : Int) ≤ 65536 := by
  refine Int.not_lt.1 fun l => ?_
  have := h 65536 (by omega)
  exact absurd this (by decide)

theorem checkHC.correct : checkHC.spec := by
  intro T _ _ _ t src seqs start si low sn longest depth
  go_verify [checkHC]
go_spec checkHC.correct
theorem hcTables.next.correct : hcTables.next.spec := by
  intro T _ _ _ ty t src seqs start si low sn longest depth
  cases ty <;> simp only [hcTables.next, hcPosition.uint16.get, hcPosition.uint16.set, hcPosition.int32.get, hcPosition.int32.set] <;> vcgen
  all_goals go_zeta
  all_goals go_split_ands
  all_goals (try dsimp only at *)
  all_goals (try simp only [Option.some.injEq] at *)
  all_goals subst_vars
  all_goals (try have W : (src.data.size : Int) ≤ 65536 := fits16 (⟪wide (T := UInt16) _ _⟫ : HcGo.Fits UInt16 _))
  all_goals first
    | assumption
    | (show (0 : Int) ≤ 0; exact Int.le_refl 0)
    | (show (0 : Int) < _; omega)
    | exact Option.some_ne_none _
    | exact (⟪sound _ _ _⟫).1
    | exact next_pre (by first | exact W | assumption) ⟪sound _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫
    | (obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := next_post ⟪sound _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪gives _ _ _ _ _ _ _ _ _ _ _ _ _ _⟫
       first | exact p1 | exact p2 | exact p3 | exact p4 | exact p5 (by assumption) | exact p6 | exact p7 | exact p8 | exact p9 | exact p10)
go_spec hcTables.next.correct
end internal.lz4block
