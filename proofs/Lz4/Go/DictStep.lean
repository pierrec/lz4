import Lz4.Go.DictSet
/-! # The steps of `compressBlockDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len bytes_set)
open Fmt (b nib ext encSeq)
namespace internal.lz4block
set_option maxHeartbeats 16000000
/-- Closes a goal that is a part of the conjunction `t`. -/
macro "part " t:term : tactic => `(tactic| first
  | exact $t | exact ($t).1 | exact ($t).2 | exact ($t).1.1 | exact ($t).1.2 | exact ($t).2.1 | exact ($t).2.2 | exact ($t).1.1.1 | exact ($t).1.1.2 | exact ($t).2.1.1 | exact ($t).2.1.2
  | exact ($t).2.2.1 | exact ($t).2.2.2 | exact ($t).1.1.1.1 | exact ($t).1.1.1.2 | exact ($t).2.2.2.1 | exact ($t).2.2.2.2 | exact ($t).1.1.1.1.1 | exact ($t).1.1.1.1.2
  | exact ($t).2.2.2.2.1 | exact ($t).2.2.2.2.2 | exact ($t).1.1.1.1.1.1 | exact ($t).1.1.1.1.1.2)
/-- Fails if the goal is not that the measure of a loop gets smaller. On other goals, Lean takes minutes to see that `measure_down` does not fit. -/
elab "is_measure" : tactic => do
  unless (← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)).cleanupAnnotations.getAppFn.isConstOf ``Std.WP.Variant.EvalsBelow do throwError "no measure"

/-- What stays the same: the sizes, and `D`, the dictionary. -/
structure Env (dst src D : Slice UInt8) (c : Option Compressor) : Prop where
  z : (dst.data.size : Int) + src.data.size < 281474976710624
  D1 : D.data.size ≤ 65536
  D0 : 1 ≤ D.data.size
  e : (c.getD default).dict = D
  S : (src.len - 14).toInt = src.data.size - 14
  L : src.len.toInt = src.data.size
section
variable {dst d src D a a' lit r e : Slice UInt8} {c c' : Option Compressor} {v : Compressor} {si di an ref off lL p n q x : Int64} {B : Bool}
theorem env (P : (dst.data.size : Int) + src.data.size < 281474976710624 ∧ indexed c) (R : (ready c' ∧ cleared c') ∧ keepsDict c' c) (h : c' = some v) : Env dst src v.dict c := by
  subst h
  have k : v.dict = (c.getD default).dict := R.2.1
  have i := P.2
  exact ⟨P.1, by rw [k]; exact i.2.1.1, by rw [k]; exact Nat.pos_of_ne_zero i.2.2, k.symm, sn_len (by have := P.1; omega), len64 src⟩
theorem dict_of (E : Env dst src D c) (K : keepsDict c' c) : (c'.getD default).dict = D := K.1.trans E.e
theorem indexed_of (P : (dst.data.size : Int) + src.data.size < 281474976710624 ∧ indexed c) (R : ready c') (K : keepsDict c' c) : indexed c' :=
  ⟨R, by have h := P.2.2.1; rw [readyDict] at *; rw [K.1, K.2]; exact h, by rw [K.1]; exact P.2.2.2⟩
theorem keeps_dict {c0 : Option Compressor} (K : keepsDict c' c) (K' : keepsDict c c0) : keepsDict c' c0 := ⟨K.1.trans K'.1, K.2.trans K'.2⟩

/-! ### Bytes of the dictionary and then `src` -/
theorem at_src {i j : Nat} (h : i < src.data.size) (e : j = (bytes D).length + i) : (bytes D ++ bytes src).getD j 0 = (src.data[i]!).toBitVec := by
  subst e
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, Bridge.getD_at, ite_eq_left h]; rfl
theorem at_dict {j : Nat} (h : j < D.data.size) : (bytes D ++ bytes src).getD j 0 = (D.data[j]!).toBitVec := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_len]; exact h), Bridge.getD_at, ite_eq_left h]; rfl
theorem num4 : (4 : Int64).toInt = 4 := rfl
theorem num1 : (1 : Int64).toInt = 1 := rfl
theorem num2 : (2 : Int64).toInt = 2 := rfl
theorem num64k : (65536 : Int64).toInt = 65536 := rfl

/-- The 4 bytes at `p` in one and at `q` in the other, from the numbers that are loaded from them. -/
theorem low_word {m : UInt64} {i : Nat} (h : i < 4) : (conv m : UInt32).toNat / 256 ^ i % 256 = m.toNat / 256 ^ i % 256 := by
  have e : (conv m : UInt32).toNat = m.toNat % 4294967296 := by
    show (UInt32.ofInt (m.toNat : Int)).toNat = _
    simp only [UInt32.ofInt, UInt32.toNat_ofNat']; omega
  rw [e]
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => omega

/-! ### Where a turn starts -/
abbrev Out (d src D : Slice UInt8) (di an si : Int64) : Prop := ((0 ≤ an.toInt ∧ an.toInt ≤ si.toInt) ∧ si.toInt ≤ 2 * src.data.size) ∧ addedDict d src D di an
theorem Env.at (E : Env dst src D c) (l : si < src.len - 14) : si.toInt < src.data.size - 14 := by have := lt64.1 l; rwa [E.S] at this
theorem added_at (A : addedDict d src D di an) : 0 ≤ di.toInt ∧ di.toInt ≤ d.data.size ∧ 0 ≤ an.toInt ∧ an.toInt ≤ src.data.size := by
  have h := A.2.2.1; have l := DictGo.Added.le A; rw [bytes_len] at h l
  exact ⟨A.1, h, A.2.1, l⟩
theorem start_added : Out dst src D 0 0 0 := ⟨⟨⟨Int.le_refl 0, Int.le_refl 0⟩, by show (0 : Int) ≤ _; omega⟩, DictGo.Added.zero⟩

/-! ### A match in `src` -/
theorem ref_pos (h : 0 ≤ ref ∧ si - ref < 65536) : 0 ≤ ref.toInt := le64.1 h.1
abbrev InS (src D : Slice UInt8) (an si lL ref off : Int64) : Prop :=
  ((((an.toInt ≤ si.toInt ∧ si.toInt < (src.len - 14).toInt) ∧ lL.toInt = si.toInt - an.toInt) ∧ ref.toInt = si.toInt - off.toInt) ∧ 0 ≤ ref.toInt) ∧ copies src D si off 4
abbrev Test (B : Bool) (C C' : Prop) [Decidable C'] : Prop := (C ∧ ∃ _ _ : UInt8, B = decide C') ∨ ¬ C ∧ B = false
theorem cand_src {m : UInt64} (E : Env dst src D c) (H : ((0 ≤ ref ∧ si - ref < 65536) ∧ ∃ a : Slice UInt8, ((a.data.size : Int) = src.len.toInt - ref.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[ref.toInt.toNat + k]!) ∧
      ∃ y : UInt32, y.toNat = Binary.valueOf false (a.data.toList.take 4) ∧ B = decide (conv m = y)) ∨ ¬ (0 ≤ ref ∧ si - ref < 65536) ∧ B = false) (t : B = true)
    (A : (a.data.size : Int) = src.len.toInt - si.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[si.toInt.toNat + k]!) (M : m.toNat = Binary.valueOf false (a.data.toList.take 8))
    (G : ref.toInt < si.toInt ∧ si.toInt - 65536 ≤ ref.toInt) (l : si < src.len - 14) (an0 : 0 ≤ an.toInt) (le : an.toInt ≤ si.toInt) : InS src D an si (si - an) ref (si - ref) := by
  have s := E.at l; have z := E.z; have L := E.L
  rcases H with ⟨⟨r0, near⟩, a', ⟨A1, A2⟩, y, hy, t'⟩ | ⟨_, t'⟩
  · have r0 : 0 ≤ ref.toInt := le64.1 r0
    have o : (si - ref).toInt = si.toInt - ref.toInt := sub64 (by omega) (by omega)
    have near := lt64.1 near; rw [o, num64k] at near
    subst t'
    have e : conv m = y := of_decide_eq_true t
    refine ⟨⟨⟨⟨⟨le, by rw [E.S]; exact s⟩, sub64 (by omega) (by omega)⟩, by omega⟩, r0⟩, by omega, by omega, by rw [bytes_len]; omega, fun i hi => ?_⟩
    have hi : i < 4 := hi
    have h1 := load_byte (src := src) (p := si.toInt.toNat) (by omega) A.2 M (show i < 8 by omega)
    have h2 := load_byte (src := src) (p := ref.toInt.toNat) (by omega) A2 hy hi
    rw [← e, low_word hi, ← h1] at h2
    rw [at_src (i := si.toInt.toNat + i) (by omega) (by omega), at_src (i := ref.toInt.toNat + i) (by omega) (by omega), UInt8.toNat_inj.1 h2]
  · subst t'; cases t
theorem get_at (E : Env dst src D c) (I : InS src D an si lL ref off) (a0 : 0 ≤ an.toInt) (h : 0 < lL ∧ 0 < ref) :
    (0 ≤ (si - 1).toInt ∧ (si - 1).toInt < src.data.size) ∧ (0 ≤ (ref - 1).toInt ∧ (ref - 1).toInt < src.data.size) ∧
    (si - 1).toInt = si.toInt - 1 ∧ (ref - 1).toInt = ref.toInt - 1 ∧ (lL - 1).toInt = lL.toInt - 1 := by
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6, _⟩ := I
  have h1 := lt64.1 h.1; have h2 := lt64.1 h.2; have z := E.z
  rw [zero64] at h1 h2; rw [E.S] at i2
  have e1 : (si - 1).toInt = si.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  have e2 : (ref - 1).toInt = ref.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  have e3 : (lL - 1).toInt = lL.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  omega
theorem back_src (E : Env dst src D c) (I : InS src D an si lL ref off) (a0 : 0 ≤ an.toInt)
    (H : Test B (0 < lL ∧ 0 < ref) (src.data[(si - 1).toInt.toNat]! = src.data[(ref - 1).toInt.toNat]!)) (t : ¬ ¬ B = true) :
    InS src D an (si - 1) (lL - 1) (ref - 1) off ∧ (lL - 1).toInt.toNat < lL.toInt.toNat := by
  rcases H with ⟨h, _, _, t'⟩ | ⟨_, t'⟩
  · subst t'
    have t := of_decide_eq_true (Classical.not_not.1 t)
    obtain ⟨g1, g2, g3, g4, g5⟩ := get_at E I a0 h
    obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩ := I
    have h1 := lt64.1 h.1; have h2 := lt64.1 h.2
    rw [zero64] at h1 h2
    refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩, by omega⟩
    have o := i6.1
    have K := DictGo.Copies.back (dict := bytes D) (src := bytes src) i6 (by omega) (by rw [bytes_len]; omega)
      (by rw [at_src (i := (si - 1).toInt.toNat) (by omega) (by omega), at_src (i := (ref - 1).toInt.toNat) (by omega) (by omega), t])
    show DictGo.Copies _ _ _ _ _
    rw [g3]; exact K
  · subst t'; exact absurd nofun t
theorem stop_at {C C' : Prop} [Decidable C'] (H : Test B C C') (t : ¬ B = true) : ¬ (C ∧ C') := by
  rintro ⟨h, h'⟩
  rcases H with ⟨_, _, _, t'⟩ | ⟨n, _⟩
  · exact t (t'.trans (decide_eq_true h'))
  · exact n h
/-- What `matchLength` asks for. -/
abbrev Call (src : Slice UInt8) (i j : Int64) : Prop := 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt < 281474976710624 ∧ (src.len - 14).toInt + 7 ≤ src.data.size ∧ (src.data.size : Int) < 281474976710624 ∧ -14 ≤ (src.len - 14).toInt
theorem call_src (E : Env dst src D c) (I : InS src D an si lL ref off) : Call src (ref + 4) (si + 4) ∧ (si + 4).toInt = si.toInt + 4 ∧ (ref + 4).toInt = ref.toInt + 4 := by
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6, _⟩ := I
  have z := E.z; have S := E.S
  have e1 : (si + 4).toInt = si.toInt + 4 := by rw [add64, num4] <;> rw [num4] <;> omega
  have e2 : (ref + 4).toInt = ref.toInt + 4 := by rw [add64, num4] <;> rw [num4] <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2⟩ <;> omega

/-- A match for the bytes at `si`. -/
structure Found (src D : Slice UInt8) (an si off n : Int64) : Prop where
  le : an.toInt ≤ si.toInt
  s : si.toInt < src.data.size - 14
  n4 : 4 ≤ n.toInt
  fits : si.toInt + n.toInt + 5 ≤ src.data.size
  c : copies src D si off n
abbrev Longer (src : Slice UInt8) (i j n : Int64) : Prop := (0 ≤ n.toInt ∧ equal src i j n) ∧ (n.toInt = 0 ∨ j.toInt + n.toInt ≤ (src.len - 14).toInt + 7)
theorem found_src (E : Env dst src D c) (I : InS src D an si lL ref off) (a0 : 0 ≤ an.toInt) (M : Longer src (ref + 4) (si + 4) n) : Found src D an si off (4 + n) := by
  obtain ⟨_, e1, e2⟩ := call_src E I
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩ := I
  obtain ⟨⟨n0, eq⟩, m⟩ := M
  have z := E.z; have S := E.S; have o := i6.1
  have e3 : (4 + n).toInt = 4 + n.toInt := by rw [add64, num4] <;> rw [num4] <;> omega
  refine ⟨i1, by omega, by omega, by omega, ?_⟩
  show DictGo.Copies _ _ _ _ _
  rw [e3]
  refine DictGo.Copies.more (n := 4) i6 (by omega) n0 fun i hi => ?_
  have := eq i hi
  rw [at_src (i := (si + 4).toInt.toNat + i) (by omega) (by omega), at_src (i := (ref + 4).toInt.toNat + i) (by omega) (by omega), this]

/-! ### A match in the dictionary -/
abbrev InD (src D : Slice UInt8) (an si lL p off : Int64) : Prop :=
  (((((an.toInt ≤ si.toInt ∧ si.toInt < (src.len - 14).toInt) ∧ lL.toInt = si.toInt - an.toInt) ∧ p.toInt = si.toInt + D.data.size - off.toInt) ∧ 0 ≤ p.toInt) ∧ p.toInt + 8 ≤ D.data.size) ∧ copies src D si off 4
theorem cand_dict {m : UInt64} (E : Env dst src D c) (K : keepsDict c' c)
    (H : B = true → ((0 ≤ p.toInt ∧ p.toInt + 8 ≤ (c'.getD default).dict.data.size) ∧ si.toInt + (c'.getD default).dict.data.size - p.toInt < 65536) ∧ loads (c'.getD default).dict p (conv m)) (t : B = true)
    (A : (a.data.size : Int) = src.len.toInt - si.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[si.toInt.toNat + k]!) (M : m.toNat = Binary.valueOf false (a.data.toList.take 8))
    (l : si < src.len - 14) (an0 : 0 ≤ an.toInt) (le : an.toInt ≤ si.toInt) : InD src D an si (si - an) p (si + D.len - p) := by
  have s := E.at l; have z := E.z; have L := E.L; have D1 := E.D1; have LD := len64 D
  have H := H t; rw [dict_of E K] at H
  obtain ⟨⟨⟨p0, p8⟩, near⟩, w⟩ := H
  have o1 : (si + D.len).toInt = si.toInt + D.data.size := by rw [add64, LD] <;> rw [LD] <;> omega
  have o : (si + D.len - p).toInt = si.toInt + D.data.size - p.toInt := by rw [sub64, o1] <;> rw [o1] <;> omega
  refine ⟨⟨⟨⟨⟨⟨le, by rw [E.S]; exact s⟩, sub64 (by omega) (by omega)⟩, by omega⟩, p0⟩, p8⟩, by omega, by omega, by rw [bytes_len]; omega, fun i hi => ?_⟩
  have hi : i < 4 := hi
  have h1 := load_byte (src := src) (p := si.toInt.toNat) (by omega) A.2 M (show i < 8 by omega)
  have h2 := w i hi
  rw [low_word hi, ← h1] at h2
  have DL := bytes_len D
  rw [at_src (i := si.toInt.toNat + i) (by omega) (by omega), show (bytes D).length + si.toInt.toNat + i - (si + D.len - p).toInt.toNat = p.toInt.toNat + i by omega, at_dict (by omega), UInt8.toNat_inj.1 h2]
theorem get_dict (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt) (h : 0 < lL ∧ 0 < p) :
    (0 ≤ (si - 1).toInt ∧ (si - 1).toInt < src.data.size) ∧ (0 ≤ (p - 1).toInt ∧ (p - 1).toInt < D.data.size) ∧
    (si - 1).toInt = si.toInt - 1 ∧ (p - 1).toInt = p.toInt - 1 ∧ (lL - 1).toInt = lL.toInt - 1 := by
  obtain ⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i7⟩, i6, _⟩ := I
  have h1 := lt64.1 h.1; have h2 := lt64.1 h.2; have z := E.z; have D1 := E.D1
  rw [zero64] at h1 h2; rw [E.S] at i2
  have e1 : (si - 1).toInt = si.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  have e2 : (p - 1).toInt = p.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  have e3 : (lL - 1).toInt = lL.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  omega
theorem back_dict (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt)
    (H : Test B (0 < lL ∧ 0 < p) (src.data[(si - 1).toInt.toNat]! = D.data[(p - 1).toInt.toNat]!)) (t : ¬ ¬ B = true) :
    InD src D an (si - 1) (lL - 1) (p - 1) off ∧ (lL - 1).toInt.toNat < lL.toInt.toNat := by
  rcases H with ⟨h, _, _, t'⟩ | ⟨_, t'⟩
  · subst t'
    have t := of_decide_eq_true (Classical.not_not.1 t)
    obtain ⟨g1, g2, g3, g4, g5⟩ := get_dict E I a0 h
    obtain ⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i7⟩, i6⟩ := I
    have h1 := lt64.1 h.1; have h2 := lt64.1 h.2; have D1 := E.D1
    rw [zero64] at h1 h2
    have DL := bytes_len D
    refine ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩, by omega⟩
    have o := i6.1
    have K := DictGo.Copies.back (dict := bytes D) (src := bytes src) i6 (by omega) (by omega)
      (by rw [at_src (i := (si - 1).toInt.toNat) (by omega) (by omega), show (bytes D).length + si.toInt.toNat - 1 - off.toInt.toNat = (p - 1).toInt.toNat by omega, at_dict (by omega), t])
    show DictGo.Copies _ _ _ _ _
    rw [g3]; exact K
  · subst t'; exact absurd nofun t
abbrev InF (src D : Slice UInt8) (si p n off : Int64) : Prop :=
  ((4 ≤ n.toInt ∧ p.toInt + n.toInt ≤ D.data.size) ∧ (n.toInt = 4 ∨ si.toInt + n.toInt ≤ (src.len - 14).toInt)) ∧ copies src D si off n
theorem start_fwd (I : InD src D an si lL p off) : InF src D si p 4 off := ⟨⟨⟨Int.le_refl _, by have := I.1.2; rw [num4]; omega⟩, .inl rfl⟩, I.2⟩
theorem sums (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt) (F : InF src D si p n off) :
    (si + n).toInt = si.toInt + n.toInt ∧ (p + n).toInt = p.toInt + n.toInt ∧ si.toInt + n.toInt < src.data.size ∧ D.len.toInt = D.data.size ∧ (n + 1).toInt = n.toInt + 1 := by
  obtain ⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i7⟩, i6⟩ := I
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, _⟩ := F
  have z := E.z; have S := E.S; have D1 := E.D1
  exact ⟨add64 (by omega) (by omega), add64 (by omega) (by omega), by omega, len64 D, one (by omega) (by omega)⟩
theorem get_fwd (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt) (F : InF src D si p n off) (h : p + n < D.len ∧ si + n < src.len - 14) :
    (0 ≤ (si + n).toInt ∧ (si + n).toInt < src.data.size) ∧ (0 ≤ (p + n).toInt ∧ (p + n).toInt < D.data.size) := by
  obtain ⟨e1, e2, e3, e4, _⟩ := sums E I a0 F
  have h1 := lt64.1 h.1; have h2 := lt64.1 h.2
  have i5 := I.1.1.2; have i1 := I.1.1.1.1.1.1; have f1 := F.1.1.1
  omega
theorem step_fwd (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt) (F : InF src D si p n off)
    (H : Test B (p + n < D.len ∧ si + n < src.len - 14) (src.data[(si + n).toInt.toNat]! = D.data[(p + n).toInt.toNat]!)) (t : ¬ ¬ B = true) :
    InF src D si p (n + 1) off ∧ ((D.data.size : Int) - p.toInt - (n + 1).toInt).toNat < ((D.data.size : Int) - p.toInt - n.toInt).toNat := by
  rcases H with ⟨h, _, _, t'⟩ | ⟨_, t'⟩
  · subst t'
    have t := of_decide_eq_true (Classical.not_not.1 t)
    obtain ⟨e1, e2, e3, e4, e5⟩ := sums E I a0 F
    have h1 := lt64.1 h.1; have h2 := lt64.1 h.2
    obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := F
    have i4 := I.1.1.1.2; have i5 := I.1.1.2; have i1 := I.1.1.1.1.1.1; have o := f4.1
    have DL := bytes_len D
    refine ⟨⟨⟨⟨by omega, by omega⟩, .inr (by omega)⟩, ?_⟩, by omega⟩
    show DictGo.Copies _ _ _ _ _
    rw [e5]
    refine DictGo.Copies.more f4 (by omega) (by omega) fun i hi => ?_
    have hi : i = 0 := by omega
    subst hi
    rw [at_src (i := (si + n).toInt.toNat) (by omega) (by omega), show (bytes D).length + si.toInt.toNat + (n.toInt.toNat + 0) - off.toInt.toNat = (p + n).toInt.toNat by omega, at_dict (by omega), t]
  · subst t'; exact absurd nofun t
theorem found_dict (E : Env dst src D c) (I : InD src D an si lL p off) (F : InF src D si p n off) : Found src D an si off n := by
  have S := E.S; have i := I.1.1.1.1.1
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := F
  exact ⟨i.1, by omega, f1, by omega, f4⟩
theorem call_wrap (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt) (F : InF src D si p n off) : Call src 0 (si + n) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := sums E I a0 F
  have S := E.S; have z := E.z; have i := I.1.1.1.1.1; have f1 := F.1.1.1
  refine ⟨Int.le_refl _, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [zero64]) <;> omega
theorem found_wrap (E : Env dst src D c) (I : InD src D an si lL p off) (a0 : 0 ≤ an.toInt) (F : InF src D si p n off) (h : p + n = D.len) (M : Longer src 0 (si + n) q) : Found src D an si off (n + q) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := sums E I a0 F
  rw [h] at e2
  have S := E.S; have z := E.z; have i := I.1.1.1.1.1; have i4 := I.1.1.1.2; have i5 := I.1.1.2
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := F
  obtain ⟨⟨n0, eq⟩, m⟩ := M
  have o := f4.1; have DL := bytes_len D
  have e3 : (n + q).toInt = n.toInt + q.toInt := add64 (by omega) (by omega)
  refine ⟨i.1, by omega, by omega, by omega, ?_⟩
  show DictGo.Copies _ _ _ _ _
  rw [e3]
  refine DictGo.Copies.more f4 (by omega) n0 fun i hi => ?_
  have := eq i hi
  rw [zero64, Int.toNat_zero] at this
  rw [at_src (i := (si + n).toInt.toNat + i) (by omega) (by omega), at_src (i := 0 + i) (by omega) (by omega), this]

/-! ### The sequence -/
abbrev Part (a src : Slice UInt8) (an si : Int64) : Prop := (a.data.size : Int) = si.toInt - an.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[an.toInt.toNat + k]!
theorem part_bytes (A : Part a src an si) (a0 : 0 ≤ an.toInt) (l : si.toInt ≤ src.data.size) : bytes a = Lz4.Enc.piece (bytes src) an.toInt.toNat (si.toInt.toNat - an.toInt.toNat) := by
  obtain ⟨z, e⟩ := A
  apply List.ext_getElem?
  intro k
  rw [Lz4.Enc.piece, List.getElem?_take, List.getElem?_drop, Bridge.getD_at, Bridge.getD_at]
  by_cases c : k < a.data.size
  · rw [ite_eq_left c, ite_eq_left (by omega), ite_eq_left (by omega), e k c]
  · rw [ite_eq_right c]; split
    · rw [ite_eq_right (by omega)]
    · rfl
theorem Found.nums (E : Env dst src D c) (F : Found src D an si off n) (a0 : 0 ≤ an.toInt) :
    (n - 4).toInt = n.toInt - 4 ∧ (si + n).toInt = si.toInt + n.toInt ∧ 1 ≤ off.toInt ∧ off.toInt < 65536 ∧ n.toInt < 281474976710624 := by
  have := F.le; have := F.s; have := F.n4; have := F.fits; have z := E.z; have o1 := F.c.1; have o2 := F.c.2.1
  exact ⟨by rw [sub64, num4] <;> rw [num4] <;> omega, add64 (by omega) (by omega), o1, by omega, by omega⟩
theorem seq_eq (E : Env dst src D c) (A : Part a src an si) (F : Found src D an si off n) (a0 : 0 ≤ an.toInt) :
    encSeq (bytes a) off.toInt.toNat ((n - 4).toInt.toNat + 4) = encSeq (Lz4.Enc.piece (bytes src) an.toInt.toNat (si.toInt.toNat - an.toInt.toNat)) off.toInt.toNat n.toInt.toNat := by
  have := F.s; have := F.n4
  rw [part_bytes A a0 (by omega), (F.nums E a0).1, show (n.toInt - 4).toNat + 4 = n.toInt.toNat by omega]
theorem next_seq (E : Env dst src D c) (O : addedDict d src D di an) (F : Found src D an si off n) (A : Part a src an si) (W : sequenced d di a off (n - 4) r q) : addedDict r src D q (si + n) := by
  have a0 := O.2.1
  have W : DictGo.Wrote _ _ (encSeq _ _ _) _ _ := W
  rw [seq_eq E A F a0] at W
  show DictGo.Added _ _ _ _ _
  rw [(F.nums E a0).2.1]
  have := F.s; have := F.fits
  exact DictGo.Added.next O F.c F.le F.n4 (by rw [bytes_len]; omega) (by rw [bytes_len]; omega) W
theorem short_seq (E : Env dst src D c) (O : addedDict d src D di an) (F : Found src D an si off n) (A : Part a src an si) (h : (d.data.size : Int) < di.toInt + seqLen a off (n - 4)) : short d src := by
  have a0 := O.2.1
  have h : (d.data.size : Int) < di.toInt + ((encSeq _ _ _).length : Int) := h
  rw [seq_eq E A F a0] at h
  have := F.s; have := F.fits
  have := DictGo.Added.short_seq O F.c F.le F.n4 (by rw [bytes_len]; omega) (by rw [bytes_len]; omega) (by rw [bytes_len]; exact h)
  rwa [bytes_len, bytes_len] at this

/-! ### What gets smaller -/
theorem left_next {an' si' : Int64} (O : Out d src D di an si) (h : an.toInt < an'.toInt) (l : an'.toInt ≤ src.data.size) (s : 0 ≤ si'.toInt) : (left src an' si').toNat < (left src an si).toNat := by
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, _⟩ := O
  have m : ((src.data.size : Int) - an'.toInt + 1) * (2 * src.data.size + 2) ≤ (src.data.size - an.toInt) * (2 * src.data.size + 2) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.add_mul, Int.one_mul] at m
  have m0 : 0 ≤ ((src.data.size : Int) - an'.toInt) * (2 * src.data.size + 2) := Int.mul_nonneg (by omega) (by omega)
  show (((src.data.size : Int) - an'.toInt) * (2 * src.data.size + 2) + (2 * src.data.size - si'.toInt)).toNat < (((src.data.size : Int) - an.toInt) * (2 * src.data.size + 2) + (2 * src.data.size - si.toInt)).toNat
  omega
theorem skip (E : Env dst src D c) (O : Out d src D di an si) (l : si < src.len - 14) :
    Out d src D di an (si + ((1 : Int64) + (si - an) >>> 7)) ∧ (left src an (si + ((1 : Int64) + (si - an) >>> 7))).toNat < (left src an si).toNat := by
  have A := added_at O.2
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := O
  have s := E.at l; have z := E.z
  have e1 : (si - an).toInt = si.toInt - an.toInt := sub64 (by omega) (by omega)
  have e2 : ((si - an) >>> 7).toInt = (si.toInt - an.toInt) / 128 := by
    show ((si - an).toBitVec.sshiftRight' ((7 : Int64).toBitVec.smod 64)).toInt = _
    rw [show (7 : Int64).toBitVec.smod 64 = 7#64 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show (si - an).toBitVec.toInt = (si - an).toInt from rfl, e1]; rfl
  have e3 : ((1 : Int64) + (si - an) >>> 7).toInt = 1 + (si.toInt - an.toInt) / 128 := by rw [add64, num1, e2] <;> rw [num1, e2] <;> omega
  have e4 : (si + ((1 : Int64) + (si - an) >>> 7)).toInt = si.toInt + 1 + (si.toInt - an.toInt) / 128 := by rw [add64, e3] <;> (try rw [e3]) <;> omega
  have m0 : 0 ≤ ((src.data.size : Int) - an.toInt) * (2 * src.data.size + 2) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨⟨⟨⟨o1, by omega⟩, by omega⟩, o4⟩, ?_⟩
  have down : ∀ {m t x y : Int}, 0 ≤ m → x < y → x < t → (m + (t - y)).toNat < (m + (t - x)).toNat := by omega
  exact down m0 (by omega) (by omega)

/-! ### The last literals -/
theorem Env.rest (E : Env dst src D c) (O : addedDict d src D di an) : (src.len - an).toInt = src.data.size - an.toInt ∧ 0 ≤ (src.len - an).toInt ∧ (src.len - an).toInt < 281474976710624 := by
  have A := added_at O; have z := E.z; have L := E.L
  have e : (src.len - an).toInt = src.data.size - an.toInt := by rw [sub64, L] <;> rw [L] <;> omega
  omega
theorem Env.di1 (E : Env dst src D c) (O : addedDict d src D di an) (z : (d.data.size : Int) = dst.data.size) : (di + 1).toInt = di.toInt + 1 := by
  have A := added_at O; have := E.z
  exact one (by omega) (by omega)
theorem short_token (O : addedDict d src D di an) (h : ¬ (0 ≤ di.toInt ∧ di.toInt < d.data.size)) : short d src := by
  have A := added_at O
  have := DictGo.Added.short O (by rw [bytes_len]; omega)
  rwa [bytes_len, bytes_len] at this
theorem ext_rest (E : Env dst src D c) (O : addedDict d src D di an) : extLen (src.len - an) = (ext (src.data.size - an.toInt.toNat)).length := by
  have A := added_at O
  show ((ext (src.len - an).toInt.toNat).length : Int) = _
  rw [(E.rest O).1, show ((src.data.size : Int) - an.toInt).toNat = src.data.size - an.toInt.toNat by omega]
theorem short_ext (E : Env dst src D c) (O : addedDict d src D di an) (z : (d.data.size : Int) = dst.data.size) (za : a.data.size = d.data.size) (h : (a.data.size : Int) < (di + 1).toInt + extLen (src.len - an)) : short d src := by
  have A := added_at O
  rw [E.di1 O z, ext_rest E O] at h
  have := DictGo.Added.short_last O (by rw [bytes_len, bytes_len]; omega)
  rwa [bytes_len, bytes_len] at this
/-- `r` has the length of the last literals before `q`. -/
theorem tail_at (E : Env dst src D c) (O : addedDict d src D di an) (z : (d.data.size : Int) = dst.data.size) (za : a.data.size = d.data.size) (X : (r.data.size : Int) = a.data.size ∧ extended a (di + 1) (src.len - an) r q) :
    q.toInt = di.toInt + 1 + (ext (src.data.size - an.toInt.toNat)).length ∧ q.toInt ≤ r.data.size ∧ (q + (src.len - an)).toInt = q.toInt + (src.data.size - an.toInt) := by
  have A := added_at O; have R := E.rest O; have z' := E.z
  have x1 : q.toInt = (di + 1).toInt + extLen (src.len - an) := X.2.1
  have x2 := X.2.2.1; rw [bytes_len] at x2
  rw [ext_rest E O, E.di1 O z] at x1
  exact ⟨x1, x2, by rw [add64, R.1] <;> rw [R.1] <;> omega⟩
theorem short_tail (E : Env dst src D c) (O : addedDict d src D di an) (z : (d.data.size : Int) = dst.data.size) (za : a.data.size = d.data.size) (X : (r.data.size : Int) = a.data.size ∧ extended a (di + 1) (src.len - an) r q)
    (h : ¬ (q + (src.len - an)).toInt ≤ r.data.size) : short d src := by
  have A := added_at O
  obtain ⟨t1, t2, t3⟩ := tail_at E O z za X
  have := X.1
  have := DictGo.Added.short_last O (by rw [bytes_len, bytes_len]; omega)
  rwa [bytes_len, bytes_len] at this
theorem block_done {t : Slice UInt8} {m : Int64} {k : Slice UInt8} (E : Env dst src D c) (O : addedDict d src D di an) (z : (d.data.size : Int) = dst.data.size) (g : 0 ≤ di.toInt ∧ di.toInt < d.data.size)
    (s : a.data.size = d.data.size ∧ ∀ k : Nat, a.data[k]! = if k = di.toInt.toNat then conv (min (src.len - an) 15 <<< 4) else d.data[k]!)
    (X : (r.data.size : Int) = a.data.size ∧ extended a (di + 1) (src.len - an) r q) (h : (q + (src.len - an)).toInt ≤ r.data.size) (A : Part lit src an src.len)
    (C : Copy t r lit q (src.len - an) m k e) : blockWith t src D (q + m) ∧ 0 < (q + m).toInt ∧ (t.data.size : Int) = dst.data.size := by
  have B := added_at O; have R := E.rest O; have z' := E.z; have L := E.L
  obtain ⟨t1, t2, t3⟩ := tail_at E O z s.1 X
  have LS : lit.data.size = src.data.size - an.toInt.toNat := by have := A.1; omega
  have X2 : DictGo.Wrote (bytes a) (di + 1).toInt (ext (src.len - an).toInt.toNat) (bytes r) q.toInt := X.2
  rw [bytes_set s.1 s.2, token0 R.2.1, E.di1 O z, R.1, show ((src.data.size : Int) - an.toInt).toNat = (bytes src).length - an.toInt.toNat by rw [bytes_len]; omega] at X2
  have H := DictGo.Added.headed O (by rw [bytes_len]; exact g.2) X2
  have x1 := X.1
  obtain ⟨W, w1, w2⟩ := wrote_copy (D := bytes r) (DictGo.Wrote.nil (by rw [bytes_len]; exact t2)) (by omega) (by rw [R.1, LS]; omega) (by omega) (by omega) h C
  have W := W.2.2
  rw [List.nil_append, part_bytes A (by omega) (by omega), w1] at W
  have V := DictGo.Headed.valid (d' := bytes t) H (by
    rw [bytes_len, show q.toInt.toNat + (src.data.size - an.toInt.toNat) = (q.toInt + (lit.data.size : Int)).toNat by omega, W]
    congr 1
    rw [Lz4.Enc.piece, List.take_of_length_le (by rw [List.length_drop, bytes_len]; omega)])
  rw [bytes_len, show q.toInt.toNat + (src.data.size - an.toInt.toNat) = (q + m).toInt.toNat by omega] at V
  exact ⟨⟨V, by omega⟩, by omega, by omega⟩
theorem short_cap' {x : Int64} {b : Bool} (B : bounded src.len x) (h : (decide (dst.len < x) && b) = true) (z : (d.data.size : Int) = dst.data.size) : short d src := by
  have h := lt64.1 (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1)
  have p : x.toInt = Lz4.Enc.bound src.len.toInt.toNat := B
  rw [len64] at h p; rw [Int.toNat_natCast] at p
  show d.data.size < Lz4.Enc.bound src.data.size; omega
theorem short_same (h : short d src) (z : (d.data.size : Int) = dst.data.size) (z' : (r.data.size : Int) = dst.data.size) : short r src := by
  have h : d.data.size < _ := h
  show r.data.size < _; omega

/-! ### What the three ways to find a match have in common, as `vcgen +jp` writes it -/
theorem chosen {Q : Prop} {X : Int64 → Prop} {s x4 x3 o r : Int64} (E : Env dst src D c) (a0 : 0 ≤ an.toInt)
    (H : (B = true ∧ ∃ s1 ref lL, ((Q ∧ InS src D an s1 lL ref (si - r) ∧ ¬ ((0 < lL ∧ 0 < ref) ∧ src.data[(s1 - 1).toInt.toNat]! = src.data[(ref - 1).toInt.toNat]!)) ∧
          ∃ m, Longer src (ref + 4) (s1 + 4) m ∧ s = s1 ∧ x4 = ref ∧ x3 = lL ∧ o = si - r ∧ n = 4 + m)) ∨
      ¬ B = true ∧ ∃ p0 b, (b = true → X p0) ∧ b = true ∧ ∃ s1 lL p, (Q ∧ InD src D an s1 lL p (si + D.len - p0) ∧ ¬ ((0 < lL ∧ 0 < p) ∧ src.data[(s1 - 1).toInt.toNat]! = D.data[(p - 1).toInt.toNat]!)) ∧
          ∃ k, (Q ∧ InF src D s1 p k (si + D.len - p0) ∧ ¬ ((p + k < D.len ∧ s1 + k < src.len - 14) ∧ src.data[(s1 + k).toInt.toNat]! = D.data[(p + k).toInt.toNat]!)) ∧
            ((p + k = D.len ∧ ∃ m, Longer src 0 (s1 + k) m ∧ s = s1 ∧ x4 = r ∧ x3 = lL ∧ o = si + D.len - p0 ∧ n = k + m) ∨
              ¬ p + k = D.len ∧ s = s1 ∧ x4 = r ∧ x3 = lL ∧ o = si + D.len - p0 ∧ n = k)) : Found src D an s o n := by
  rcases H with ⟨_, _, _, _, ⟨_, I, _⟩, _, M, rfl, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, I, _⟩, _, ⟨_, F, _⟩, ⟨h, _, M, rfl, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact found_src E I a0 M
  · exact found_wrap E I a0 F h M
  · exact found_dict E I F
/-- Where a match ends. -/
theorem Found.next (E : Env dst src D c) (F : Found src D an si off n) (O : Out d src D di an x) :
    0 ≤ (si + n).toInt ∧ (si + n).toInt ≤ 2 * src.data.size ∧ (si + n - 2).toInt = (si + n).toInt - 2 ∧ (left src (si + n) (si + n)).toNat < (left src an x).toNat := by
  have N := F.nums E O.2.2.1
  have := F.le; have := F.s; have := F.n4; have := F.fits; have z := E.z; have a0 := O.1.1.1
  exact ⟨by omega, by omega, by rw [sub64, num2] <;> rw [num2] <;> omega, left_next O (by omega) (by omega) (by omega)⟩
/-! ### After a panic -/
theorem same_refl (s : Slice UInt8) : same s s := rfl
theorem calm {r : Option (Option Go2Lean.Err)} (h : ¬ r = none ∧ (r.getD default = none ↔ (some (none : Option Go2Lean.Err)).getD default = none ∧ ¬ False)) : r.getD default = none := h.2.2 ⟨rfl, id⟩
theorem ready_lost {β : Type} {p q : String} {x : β} (R : ready c) :
    ready (Option.map (fun v => ({ table := Slice.lost p x v.table, inUse := Slice.lost q x v.inUse, dict := v.dict, dictData := v.dictData } : Compressor)) c) := by
  obtain ⟨n, t, u⟩ := R
  cases c with
  | none => exact absurd rfl n
  | some v => exact ⟨some_ne, (Slice.lost_data_size ..).trans t, (Slice.lost_data_size ..).trans u⟩
theorem keeps_lost {β : Type} {p q : String} {x : β} :
    keepsDict (Option.map (fun v => ({ table := Slice.lost p x v.table, inUse := Slice.lost q x v.inUse, dict := v.dict, dictData := v.dictData } : Compressor)) c) c := by
  cases c <;> exact ⟨rfl, rfl⟩
theorem lost_size {β : Type} {p : String} {x : β} : ((Slice.lost p x dst).data.size : Int) = dst.data.size := by rw [Slice.lost_data_size]
end
end internal.lz4block
