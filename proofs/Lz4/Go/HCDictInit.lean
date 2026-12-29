import Lz4.Go.HCBlock
import Lz4.Go.DictInit
import Lz4.Go.DictStep
/-! # `CompressorHC.initDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
open HcGo (entry)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true
section
variable {v : CompressorHC} {c : Option CompressorHC} {d e : hcDict} {dict : Slice UInt8} {hash hash' chain chain' : Slice Int32} {j : Int64} {h : UInt32}
theorem num3 : (3 : Int64).toInt = 3 := rfl
theorem hc_ne (R : readyHC c) : ¬ c = none := R.1
theorem hc_set (R : readyHC (some v)) (x : Option hcDict) : readyHC (some { small := v.small, large := v.large, smallDirty := v.smallDirty, largeDirty := v.largeDirty, dict := x }) :=
  ⟨some_ne, R.2.1, R.2.2⟩
theorem entry_i32 (j0 : 0 ≤ j.toInt) (jl : j.toInt < 65536) : entry (conv j : Int32) = j.toInt.toNat := by
  have e : (conv j : Int32).toInt = j.toInt := by
    show (Int32.ofInt j.toInt).toInt = _
    rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  show ((conv j : Int32).toInt % 4294967296).toNat = _
  rw [e]; omega
theorem indexing_start {s : Int64} {b : Slice UInt8} (z : chain.data.size = 65536) (a : hcTables UInt16) (l : Option (hcTables Int32)) (x y : Bool) :
    indexing (some { small := a, large := l, smallDirty := x, largeDirty := y, dict := some { dict := dict, tables := { hashTable := Slice.ofList (List.replicate 65536 0), chainTable := chain, start := s }, buf := b } }) dict 0 :=
  ⟨_, rfl, rfl, zeros_len _, z, fun h hh => .inl (zeros_entry rfl h hh), fun p hp => absurd hp (by rw [zero64]; omega)⟩
theorem indexing_sizes (I : indexing (some v) dict j) (E : v.dict = some d) : d.tables.hashTable.data.size = 65536 ∧ d.tables.chainTable.data.size = 65536 := by
  obtain ⟨_, e, _, i⟩ := I
  cases E.symm.trans e
  exact ⟨i.1, i.2.1⟩
theorem indexing_ne (I : indexing (some v) dict j) : ¬ v.dict = none := by
  obtain ⟨_, e, _⟩ := I
  exact fun z => nomatch z.symm.trans e
theorem at_hash (I : indexing (some v) dict j) (E : v.dict = some d) (H : ∃ x, hashes x h) : 0 ≤ (conv h : Int64).toInt ∧ (conv h : Int64).toInt < d.tables.hashTable.data.size := by
  obtain ⟨_, H⟩ := H
  have := hashes_lt H; have := (indexing_sizes I E).1
  rw [conv_uint32_int64]; omega
theorem at_pos (z : dict.data.size ≤ 65536) (h : j + 4 ≤ dict.len) (j0 : 0 ≤ j.toInt) (jl : j.toInt = 0 ∨ j.toInt + 3 ≤ dict.data.size) :
    j.toInt + 4 ≤ dict.data.size ∧ (j + 1).toInt = j.toInt + 1 ∧ (j &&& 65535).toInt = j.toInt := by
  have h := le64.1 h
  rw [add64, len64, num4] at h <;> (try rw [num4]) <;> (try omega)
  exact ⟨h, by rw [add64, num1] <;> rw [num1] <;> omega, by rw [and_low j0]; omega⟩
theorem at_end (h : ¬ j + 4 ≤ dict.len) (z : dict.data.size ≤ 65536) (j0 : 0 ≤ j.toInt) (jl : j.toInt = 0 ∨ j.toInt + 3 ≤ dict.data.size) : dict.data.size < j.toInt + 4 := by
  have h := mt le64.2 h
  rw [add64, len64, num4] at h <;> (try rw [num4]) <;> omega
theorem indexing_step (I : indexing (some v) dict j) (z : dict.data.size ≤ 65536) (j0 : 0 ≤ j.toInt) (jl : j.toInt + 4 ≤ dict.data.size)
    (n : (j + 1).toInt = j.toInt + 1) (m : (j &&& 65535).toInt = j.toInt) (H : ∃ x, hashes x h)
    (cz : chain'.data.size = d.tables.chainTable.data.size) (hc : ∀ k : Nat, chain'.data[k]! = if k = (j &&& 65535).toInt.toNat then e.tables.hashTable.data[(conv h : Int64).toInt.toNat]! else d.tables.chainTable.data[k]!)
    (hz : hash'.data.size = d.tables.hashTable.data.size) (hh : ∀ k : Nat, hash'.data[k]! = if k = (conv h : Int64).toInt.toNat then conv j else d.tables.hashTable.data[k]!)
    (E : v.dict = some d) (E' : v.dict = some e) {s : Int64} {b : Slice UInt8} (a : hcTables UInt16) (l : Option (hcTables Int32)) (x y : Bool) :
    indexing (some { small := a, large := l, smallDirty := x, largeDirty := y, dict := some { dict := d.dict, tables := { hashTable := hash', chainTable := chain', start := s }, buf := b } }) dict (j + 1) := by
  obtain ⟨_, q, B, i1, i2, i3, i4⟩ := I
  cases E.symm.trans E'; cases E.symm.trans q
  obtain ⟨_, H⟩ := H; have H := hashes_lt H
  rw [conv_uint32_int64, Int.toNat_natCast] at hc hh
  rw [m] at hc
  refine ⟨_, rfl, B, hz.trans i1, cz.trans i2, fun k hk => ?_, fun p hp => ?_⟩
  · show entry hash'.data[k]! = 0 ∨ entry hash'.data[k]! + 4 ≤ _
    rw [hh, n]
    split
    · rw [entry_i32 j0 (by omega)]; right; omega
    · have := i3 k hk; omega
  · show entry chain'.data[p]! = 0 ∨ entry chain'.data[p]! < p
    rw [hc]; rw [n] at hp
    split
    · have := i3 _ H; omega
    · exact i4 p (by omega)
theorem indexing_done (I : indexing c dict j) (e : dict.data.size < j.toInt + 4) (j0 : 0 ≤ j.toInt) (z : dict.data.size ≤ 65536) (jl : j.toInt = 0 ∨ j.toInt + 3 ≤ dict.data.size) : readyDictHC c ∧ holdsDictHC c dict := by
  obtain ⟨d, q, B, i1, i2, i3, i4⟩ := I
  have s : d.dict.data.size = dict.data.size := by have := congrArg List.length B; rwa [bytes_len, bytes_len] at this
  refine ⟨fun d' q' => ?_, d, q, B⟩
  cases q.symm.trans q'
  rw [s]
  exact ⟨z, i1, i2, fun h hh => by have := i3 h hh; omega, fun p hp => i4 p (by omega)⟩
theorem holds_same (z : e.dict.len = dict.len) (h : ∀ i : Nat, i < d.dict.data.size → i < dict.data.size → d.dict.data[i]! = dict.data[i]!) (E : v.dict = some d) (E' : v.dict = some e) : holdsDictHC (some v) dict := by
  cases E.symm.trans E'
  have z' : d.dict.data.size = dict.data.size := by have := congrArg Int64.toInt z; rw [len64, len64] at this; omega
  refine ⟨d, E, ?_⟩
  apply List.ext_getElem?
  intro k
  rw [Bridge.getD_at, Bridge.getD_at, z']
  split
  · rw [h k (by omega) (by omega)]
  · rfl
theorem same_pos (E : v.dict = some d) (E' : v.dict = some e) (z : e.dict.len = dict.len) (p : 0 < (dict.data.size : Int)) : 0 < d.dict.data.size := by
  cases E.symm.trans E'
  have := congrArg Int64.toInt z; rw [len64, len64] at this; omega
theorem hc_some (h : ¬ v.dict.isNone = true) : ¬ v.dict = none := fun z => h (by rw [z]; rfl)
theorem chain_size (R : readyDictHC (some v)) (E : v.dict = some d) : d.tables.chainTable.data.size = 65536 := (R d E).2.2.1
end
theorem CompressorHC.initDict.correct : CompressorHC.initDict.spec := by
  intro c dict
  vcgen [CompressorHC.initDict]
  all_goals clear_lets
  tidy
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals (try with_reducible first
    | assumption
    | exact some_ne
    | exact Int.le_refl 0
    | exact hc_ne ⟪_⟫
    | exact hc_some ⟪_⟫
    | exact indexing_ne ⟪_⟫)
  all_goals (try dsimp only at *)
  all_goals have z := ⟪((Slice.data dict).size : Int) ≤ 65536⟫
  all_goals (try (rename (some _ : Option hcDict) = some _ => q; cases q))
  all_goals (try with_reducible first
    | exact hc_set ⟪_⟫ _
    | exact indexing_start (zeros_len _) _ _ _ _
    | exact indexing_start (chain_size ⟪_⟫ ⟪_⟫) _ _ _ _
    | exact same_pos ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫
    | exact holds_same ⟪_⟫ (⟪true = true → _⟫ rfl) ⟪_⟫ ⟪_⟫)
  all_goals (try have P := at_pos (Int.ofNat_le.1 z) ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try have D := indexing_done ⟪_⟫ (at_end ⟪_⟫ (Int.ofNat_le.1 z) ⟪_⟫ ⟪_⟫) ⟪_⟫ (Int.ofNat_le.1 z) ⟪_⟫)
  all_goals (try with_reducible first | exact D.1 | exact D.2)
  all_goals (try (have H := at_hash ⟪indexing _ _ _⟫ ⟪_⟫ ⟨_, ⟪_⟫⟩; with_reducible first | exact H.1 | exact H.2))
  all_goals (try with_reducible exact indexing_step ⟪_⟫ (Int.ofNat_le.1 z) ⟪_⟫ P.1 P.2.1 P.2.2 ⟨_, ⟪_⟫⟩ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ _ _ _ _)
  all_goals (try have S := indexing_sizes ⟪_⟫ ⟪_⟫)
  all_goals (try rw [len64] at *)
  all_goals (try rw [zero64])
  all_goals omega
go_spec CompressorHC.initDict.correct
end internal.lz4block
