import Lz4.Go.Dict
/-! # The index of `Compressor`'s dictionary -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

section
variable {t t' : Slice UInt16} {u u' : Slice UInt32} {n : Nat} {h x : UInt32} {j : Int64} {v : Compressor}
/-- What tests and sets bit `h % 65536` of `inUse`. -/
abbrev mask (h : UInt32) : UInt32 := if ((h &&& 65535) % 32).toNat < 32 then 1 <<< UInt32.ofNat ((h &&& 65535) % 32).toNat else 0
theorem mask_eq (h : UInt32) : mask h = 1 <<< UInt32.ofNat (h.toNat % 32) := by
  rw [mask, Bridge.bit, ite_eq_left (by omega)]
theorem mask_bit {w : UInt32} (e : ¬ w &&& mask h = 0) : w.toNat.testBit (h.toNat % 65536 % 32) = true := by
  refine Classical.byContradiction fun c => e ?_
  have z := Bridge.setBit 0 (h.toNat % 32)
  apply UInt32.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mask_eq, UInt32.toNat_and, Nat.testBit_and, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit]
  by_cases l : i < 32
  · have z := z i (by omega) l
    rw [show (0 : UInt32) ||| 1 <<< UInt32.ofNat (h.toNat % 32) = 1 <<< UInt32.ofNat (h.toNat % 32) from UInt32.zero_or] at z
    rw [z, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit, Bool.false_or]
    by_cases q : h.toNat % 32 = i
    · subst q; rw [show h.toNat % 65536 % 32 = h.toNat % 32 by omega] at c; rw [Bool.eq_false_iff.2 c]; rfl
    · rw [decide_eq_false q, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

theorem indexed_get (I : DictGo.Indexed t u n) (n0 : n ≠ 0) (e : ¬ u.data[(conv ((h &&& 65535) / 32) : Int64).toInt.toNat]! &&& mask h = 0) :
    (t.data[(conv (h &&& 65535) : Int64).toInt.toNat]!).toNat + 8 ≤ n := by
  rw [Bridge.word, Int.toNat_natCast] at e
  rw [Bridge.index, Int.toNat_natCast]
  exact I.2.2 n0 _ (by omega) (mask_bit e)
theorem indexed_set (I : DictGo.Indexed t u n) (nl : n ≤ 65536) (j0 : 0 ≤ j.toInt) (jl : j.toInt + 8 ≤ n) (tz : t'.data.size = t.data.size) (uz : u'.data.size = u.data.size)
    (ht : ∀ k : Nat, t'.data[k]! = if k = (conv (h &&& 65535) : Int64).toInt.toNat then conv j else t.data[k]!)
    (hu : ∀ k : Nat, u'.data[k]! = if k = (conv ((h &&& 65535) / 32) : Int64).toInt.toNat then u.data[(conv ((h &&& 65535) / 32) : Int64).toInt.toNat]! ||| mask h else u.data[k]!) :
    DictGo.Indexed t' u' n := by
  refine ⟨tz.trans I.1, uz.trans I.2.1, fun n0 H hH b => ?_⟩
  rw [Bridge.word, Int.toNat_natCast] at hu
  rw [Bridge.index, Int.toNat_natCast] at ht
  rw [ht]
  by_cases c : H = h.toNat % 65536
  · rw [ite_eq_left c, Bridge.conv16]; omega
  · rw [ite_eq_right c]
    refine I.2.2 n0 H hH ?_
    rw [hu] at b
    by_cases w : H / 32 = h.toNat % 65536 / 32
    · rw [ite_eq_left w, ← w, mask_eq, Bridge.setBit _ _ _ (by omega) (by omega), decide_eq_false (by omega), Bool.or_false] at b; exact b
    · rwa [ite_eq_right w] at b
theorem zeros32 (i : Nat) (hi : i < 2048) : (Slice.ofList (List.replicate 2048 (0 : UInt32))).data[i]! = 0 := by
  rw [Slice.ofList_replicate_getElem!, ite_eq_left hi]
theorem indexed_none (tz : t.data.size = 65536) : DictGo.Indexed t (Slice.ofList (List.replicate 2048 0)) n := by
  refine ⟨tz, Slice.ofList_replicate_data_size _ _ _, fun _ H hH b => ?_⟩
  rw [show (Slice.ofList (List.replicate 2048 (0 : UInt32))).data[H / 32]! = 0 by
    exact zeros32 _ (by omega)] at b
  rw [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit] at b; cases b
variable {d : dictData}
theorem indexed_ne {c : Option Compressor} (X : indexed c) : ¬ c = none := X.1.1
theorem indexed_at (X : indexed (some v)) (e : v.dictData = some d) : DictGo.Indexed d.table d.inUse v.dict.data.size ∧ v.dict.data.size ≠ 0 ∧ v.dict.data.size ≤ 65536 :=
  ⟨X.2.1.2.2 d e, X.2.2, X.2.1.1⟩
theorem indexed_get' {d d' : dictData} (X : indexed (some v)) (e : ¬ d.inUse.data[(conv ((h &&& 65535) / 32) : Int64).toInt.toNat]! &&& mask h = 0) (E : v.dictData = some d) (E' : v.dictData = some d') :
    (conv d'.table.data[(conv (h &&& 65535) : Int64).toInt.toNat]! : Int64).toInt + 8 ≤ v.dict.data.size ∧ 0 ≤ (conv d'.table.data[(conv (h &&& 65535) : Int64).toInt.toNat]! : Int64).toInt := by
  cases E.symm.trans E'
  have ⟨I, n0, _⟩ := indexed_at X E
  have := indexed_get I n0 e
  rw [conv_uint16_int64]; omega
theorem word_at (I : DictGo.Indexed t u n) (h : UInt32) : 0 ≤ (conv ((h &&& 65535) / 32) : Int64).toInt ∧ (conv ((h &&& 65535) / 32) : Int64).toInt < (u.data.size : Int) := by
  have := I.2.1; rw [Bridge.word]; omega
theorem index_at (I : DictGo.Indexed t u n) (h : UInt32) : 0 ≤ (conv (h &&& 65535) : Int64).toInt ∧ (conv (h &&& 65535) : Int64).toInt < (t.data.size : Int) := by
  have := I.1; rw [Bridge.index]; omega
theorem word_of {a s : Slice UInt8} {p : Nat} {y : UInt32} (e : ∀ k : Nat, k < a.data.size → a.data[k]! = s.data[p + k]!) (z : 4 ≤ a.data.size) (hy : y.toNat = Binary.valueOf false (a.data.toList.take 4))
    (hx : ¬ decide (¬ y = x) = true) : DictGo.Word s.data p x := by
  have hx : y = x := by simpa using hx
  subst hx; exact fun _ hi => load_byte z e hy hi
theorem off_near {si p : Int64} (X : indexed (some v)) (h : ¬ 65536 ≤ si + v.dict.len - p) (s0 : 0 ≤ si.toInt) (s1 : si.toInt < 281474976710624) (p0 : 0 ≤ p.toInt) (p1 : p.toInt ≤ 65536) :
    si.toInt + v.dict.data.size - p.toInt < 65536 := by
  have n1 : v.dict.data.size ≤ 65536 := X.2.1.1
  have c : (65536 : Int64).toInt = 65536 := rfl
  have L := len64 v.dict
  have e : (si + v.dict.len).toInt = si.toInt + v.dict.data.size := by rw [add64, L] <;> rw [L] <;> omega
  have h := mt le64.2 h
  rw [sub64, e, c] at h <;> (try rw [e]) <;> omega
end

theorem Compressor.dictPos.correct : Compressor.dictPos.spec := by
  intro c h si x
  vcgen [Compressor.dictPos]
  tidy
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals have X := ⟪indexed _⟫
  all_goals (try with_reducible first | exact indexed_ne X | exact some_ne)
  all_goals (try exact fun z => X.2.2 (X.2.1.2.1 z))
  all_goals first
    | have I := (indexed_at X ⟪Compressor.dictData _ = some _⟫).1
      with_reducible first
        | exact (word_at I _).1 | exact (word_at I _).2
        | exact (index_at I _).1 | exact (index_at I _).2
    | skip
  all_goals have G := indexed_get' (h := h) X ⟪_⟫ ⟪_⟫ ⟪_⟫
  all_goals have n1 := X.2.1.1
  all_goals (try simp only [Option.getD_some] at *)
  all_goals (try rw [len64] at *)
  all_goals (try with_reducible first | exact G.1 | exact G.2)
  all_goals (try omega)
  · exact off_near X ⟪_⟫ ⟪_⟫ ⟪_⟫ G.2 (by omega)
  · exact word_of ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫
go_spec Compressor.dictPos.correct
end internal.lz4block
