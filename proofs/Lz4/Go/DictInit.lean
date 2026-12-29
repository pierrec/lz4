import Lz4.Go.DictSet
/-! # `initDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

/-- Drops the code that `vcgen` leaves as the value of a local: it is long, and each tactic would go through it. -/
elab "clear_lets" : tactic => do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  for d in (← g.getDecl).lctx do
    if d.isLet then g ← g.tryClear d.fvarId
  Lean.Elab.Tactic.replaceMainGoal [g]
section
variable {v : Compressor} {d : dictData} {a dict : Slice UInt8} {t : Slice UInt16} {u : Slice UInt32} {j : Int64} {h : UInt32}
/-- `a` is the last 64 KiB of `dict`. -/
def Last (a dict : Slice UInt8) : Prop := bytes a = (bytes dict).drop (dict.data.size - 65536) ∧ a.data.size ≤ 65536
theorem last_all (h : ¬ 65536 < dict.len) : Last dict dict := by
  have h := mt lt64.2 h
  rw [len64, show (65536 : Int64).toInt = 65536 from rfl] at h
  exact ⟨by rw [Nat.sub_eq_zero_of_le (by omega), List.drop_zero], by omega⟩
theorem last_cut (h : 65536 < dict.len) (z : (a.data.size : Int) = Int64.toInt dict.len - (dict.len - 65536).toInt)
    (e : ∀ k : Nat, k < a.data.size → a.data[k]! = dict.data[(dict.len - 65536).toInt.toNat + k]!) : Last a dict := by
  have h := lt64.1 h
  have c : (65536 : Int64).toInt = 65536 := rfl
  have m := dict.len.toInt_lt
  have s : (dict.len - 65536).toInt = dict.data.size - 65536 := by rw [sub64, c, len64] <;> rw [c] <;> omega
  rw [len64, c] at h; rw [s, len64] at z; rw [s] at e
  refine ⟨?_, by omega⟩
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_drop, Bridge.getD_at, Bridge.getD_at]
  by_cases l : k < a.data.size
  · rw [ite_eq_left l, ite_eq_left (by omega), e k l, show ((dict.data.size : Int) - 65536).toNat = dict.data.size - 65536 by omega]
  · rw [ite_eq_right l, ite_eq_right (by omega)]
theorem ready_set (R : ready (some v)) (D : Slice UInt8) (o : Option dictData) : ready (some { table := v.table, inUse := v.inUse, dict := D, dictData := o }) := ⟨some_ne, R.2.1, R.2.2⟩
theorem dict_none (I : readyDict (some v)) : readyDict (some { table := v.table, inUse := v.inUse, dictData := v.dictData }) :=
  ⟨Nat.zero_le _, fun _ => rfl, fun d e => ⟨(I.2.2 d e).1, (I.2.2 d e).2.1, fun n0 => absurd rfl n0⟩⟩
theorem window_none (l : Last a dict) (z : a.len = 0) : window (some { table := v.table, inUse := v.inUse, dictData := v.dictData }) dict := by
  show bytes default = _
  rw [← l.1, List.eq_nil_of_length_eq_zero (l := bytes a) (by rw [bytes_len]; exact size_of_len z)]; rfl
theorem window_same (l : Last a dict) (z : v.dict.len = a.len) (e : ∀ i : Nat, i < v.dict.data.size → i < a.data.size → v.dict.data[i]! = a.data[i]!) : window (some v) dict := by
  have z' : v.dict.data.size = a.data.size := by have := congrArg Int64.toInt z; rw [len64, len64] at this; omega
  show bytes v.dict = _
  rw [← l.1]
  apply List.ext_getElem?
  intro k
  rw [Bridge.getD_at, Bridge.getD_at, z']
  split
  · rw [e k (by omega) (by omega)]
  · rfl
theorem window_of {c : Option Compressor} (l : Last a dict) (H : holdsDict c a) : window c dict := by
  show bytes (c.getD default).dict = _
  rw [H.1]; exact l.1
theorem dict_new (l : Last a dict) (tz : t.data.size = 65536) (T : Slice UInt16) (U : Slice UInt32) :
    readyDict (some { table := T, inUse := U, dict := a, dictData := some { table := t, inUse := Slice.ofList (List.replicate 2048 0) } }) :=
  ⟨l.2, nofun, fun d e => by cases e; exact indexed_none tz⟩
theorem holds_new (z : ¬ a.len = 0) (T : Slice UInt16) (U : Slice UInt32) (d : dictData) : holdsDict (some { table := T, inUse := U, dict := a, dictData := some d }) a :=
  ⟨rfl, some_ne, fun e => z (len_of_size e)⟩
theorem at_len (z : a.data.size ≤ 65536) (h : j + 8 ≤ a.len) (j0 : 0 ≤ j.toInt) (jl : j.toInt ≤ a.data.size + 2) :
    j.toInt + 8 ≤ a.data.size ∧ (j + 3).toInt = j.toInt + 3 := by
  have c : (8 : Int64).toInt = 8 := rfl
  have c' : (3 : Int64).toInt = 3 := rfl
  have h := le64.1 h
  rw [add64, len64, c] at h <;> (try rw [c]) <;> (try omega)
  exact ⟨h, by rw [add64, c'] <;> rw [c'] <;> omega⟩
theorem dict_at (I : readyDict (some v)) (E : v.dictData = some d) : DictGo.Indexed d.table d.inUse v.dict.data.size := I.2.2 d E
theorem dict_step {t' : Slice UInt16} {u' : Slice UInt32} (I : readyDict (some v)) (H : holdsDict (some v) a) (E : v.dictData = some d) (j0 : 0 ≤ j.toInt) (jl : j.toInt + 8 ≤ a.data.size) (T : Slice UInt16) (U : Slice UInt32)
    (tz : t'.data.size = d.table.data.size) (ht : ∀ k : Nat, t'.data[k]! = if k = (conv (h &&& 65535) : Int64).toInt.toNat then conv j else d.table.data[k]!)
    (uz : u'.data.size = d.inUse.data.size)
    (hu : ∀ k : Nat, u'.data[k]! = if k = (conv ((h &&& 65535) / 32) : Int64).toInt.toNat then d.inUse.data[(conv ((h &&& 65535) / 32) : Int64).toInt.toNat]! ||| mask h else d.inUse.data[k]!) :
    readyDict (some { table := T, inUse := U, dict := v.dict, dictData := some { table := t', inUse := u' } }) := by
  have e : v.dict = a := H.1
  refine ⟨I.1, nofun, fun d' q => ?_⟩
  cases q
  exact indexed_set (I.2.2 d E) I.1 j0 (by show _ ≤ (v.dict.data.size : Int); rw [e]; exact jl) tz uz ht hu
theorem holds_step (H : holdsDict (some v) a) (T : Slice UInt16) (U : Slice UInt32) (d : dictData) : holdsDict (some { table := T, inUse := U, dict := v.dict, dictData := some d }) a := ⟨H.1, some_ne, H.2.2⟩
theorem data_some {o : Option dictData} (h : ¬ o.isNone = true) : ¬ o = none := fun z => h (by rw [z]; rfl)
theorem size_pos (z : ¬ a.len = 0) : 0 < a.data.size := Nat.pos_of_ne_zero fun e => z (len_of_size e)
theorem cut_len (h : 65536 < dict.len) : 0 ≤ (dict.len - 65536).toInt ∧ (dict.len - 65536).toInt ≤ dict.data.size := by
  have h := lt64.1 h
  have c : (65536 : Int64).toInt = 65536 := rfl
  have m := dict.len.toInt_lt
  have L := len64 dict
  rw [c, L] at h
  have e : (dict.len - 65536).toInt = dict.data.size - 65536 := by rw [sub64, c, L] <;> rw [c, L] <;> omega
  rw [e]; omega
theorem j_down {n : Int} (e : (j + 3).toInt = j.toInt + 3) (h : j.toInt + 8 ≤ n) : (n - (j + 3).toInt + 3).toNat < (n - j.toInt + 3).toNat := by omega
theorem holds_data (H : holdsDict (some v) a) : ¬ v.dictData = none := H.2.1
end

theorem Compressor.initDict.correct : Compressor.initDict.spec := by
  intro c dict
  vcgen [Compressor.initDict]
  all_goals clear_lets
  tidy
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals (try have T := last_cut ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try have T := last_all ⟪_⟫)
  all_goals (try with_reducible first
    | assumption
    | exact ready_ne ⟪_⟫
    | exact some_ne
    | exact window_of T ⟪_⟫
    | exact ready_set ⟪_⟫ _ _
    | exact dict_none ⟪_⟫
    | exact window_none T ⟪_⟫
    | exact holds_new ⟪_⟫ _ _ _
    | exact holds_step ⟪_⟫ _ _ _
    | exact holds_data ⟪_⟫
    | exact Int.le_refl 0)
  all_goals (try dsimp only at *)
  all_goals (try rw [len64] at *)
  all_goals (try have K := at_len (j := j) T.2 ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try have C := cut_len ⟪_⟫)
  all_goals (try have D := dict_at ⟪readyDict _⟫ ⟪_⟫)
  all_goals (try with_reducible first
    | exact ready_set ⟪_⟫ _ _
    | exact holds_step ⟪_⟫ _ _ _
    | exact (word_at D _).1 | exact (word_at D _).2 | exact (index_at D _).1 | exact (index_at D _).2
    | exact data_some ⟪_⟫
    | exact window_same T ⟪_⟫ (⟪true = true → _⟫ rfl)
    | exact size_pos ⟪_⟫ | (rw [← ⟪Slice.len _ = Slice.len _⟫] at *; exact size_pos ⟪_⟫)
    | exact C.1 | exact C.2
    | exact j_down K.2 K.1)
  all_goals (try with_reducible exact dict_step ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ K.1 _ _ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try exact dict_new T D.1 _ _)
  all_goals (try exact dict_new T (Slice.ofList_replicate_data_size _ _ _) _ _)
  all_goals (first | omega | (rw [zero64]; omega))
go_spec Compressor.initDict.correct
end internal.lz4block
