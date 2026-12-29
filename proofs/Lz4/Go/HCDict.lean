import Lz4.Go.HCDictInit
/-! # `CompressorHC.CompressBlockWithDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
open HcGo (entry)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true
section
variable {v : CompressorHC} {c c' : Option CompressorHC} {d : hcDict} {a b src dst dict : Slice UInt8} {l : Option (hcTables Int32)} {n : Int64}
theorem hc_dict (R : readyDictHC c) (K : keepsDictHC c' c) : readyDictHC c' := fun d e => R d (Eq.trans (Eq.symm K) e)
theorem hc_buf (R : readyDictHC (some v)) (E : v.dict = some d) (s : hcTables UInt16) (x y : Bool) :
    readyDictHC (some { small := s, large := l, smallDirty := x, largeDirty := y, dict := some { dict := d.dict, tables := d.tables, buf := b } }) := fun _ e => by
  cases e; exact R d E
theorem hc_after (R : readyHC (some v)) (w : whole l) (x : Option hcDict) :
    readyHC (some { small := v.small, large := l, smallDirty := v.smallDirty, largeDirty := true, dict := x }) :=
  ⟨some_ne, R.2.1, fun t e => by have e : l = some t := e; subst e; exact ⟨w.2.1, w.2.2, rfl, nofun⟩⟩
theorem holds_ne (H : holdsDictHC (some v) a) : ¬ v.dict = none := by
  obtain ⟨_, e, _⟩ := H; exact fun z => nomatch z.symm.trans e
/-- The index of the dictionary, for a source that starts with it. -/
theorem sound_dict (R : readyDictHC (some v)) (H : holdsDictHC (some v) a) (E : v.dict = some d) (z : 0 < a.data.size) (le : a.data.size ≤ b.data.size) :
    sound (some { hashTable := d.tables.hashTable, chainTable := d.tables.chainTable, start := a.len }) b a.len := by
  obtain ⟨_, e, B⟩ := H
  cases E.symm.trans e
  have s : d.dict.data.size = a.data.size := by have := congrArg List.length B; rwa [bytes_len, bytes_len] at this
  obtain ⟨i0, i1, i2, i3, i4⟩ := R d E
  rw [s] at i0 i3 i4
  have L := len64 a
  refine ⟨some_ne, ?_, i1, i2, by omega, fun e => ?_, fun p => p + 4 ≤ a.data.size, ?_, ?_, ?_⟩
  · show 0 ≤ a.len.toInt ∧ a.len.toInt ≤ _; omega
  · have e : a.len.toInt = 0 := e; omega
  · intro p hp; show p < a.len.toInt.toNat; omega
  · exact i3
  · intro p hp _
    show entry d.tables.chainTable.data[p % 65536]! = 0 ∨ entry d.tables.chainTable.data[p % 65536]! + 4 ≤ _ ∧ entry d.tables.chainTable.data[p % 65536]! < p
    rw [Nat.mod_eq_of_lt (by omega)]
    have := i4 p hp; omega
theorem bytes_append (z : b.data.size = a.data.size + src.data.size) (h : ∀ k : Nat, b.data[k]! = if k < a.data.size then a.data[k]! else src.data[k - a.data.size]!) : bytes b = bytes a ++ bytes src := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_append, bytes_len, Bridge.getD_at, Bridge.getD_at, Bridge.getD_at, h k]
  by_cases c : k < a.data.size
  · rw [ite_eq_left c, ite_eq_left c, ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right c]
    by_cases c' : k - a.data.size < src.data.size
    · rw [ite_eq_left c', ite_eq_left (by omega)]
    · rw [ite_eq_right c', ite_eq_right (by omega)]
theorem with_dict (L : Last a dict) (B : blockFor dst b a.len n) (z : b.data.size = a.data.size + src.data.size)
    (h : ∀ k : Nat, b.data[k]! = if k < a.data.size then a.data[k]! else src.data[k - a.data.size]!) : blockWith dst src dict n := by
  obtain ⟨V, n1⟩ := B
  refine ⟨?_, n1⟩
  rw [len64, Int.toNat_natCast, bytes_append z h, ← bytes_len a, List.take_left, List.drop_left, L.1] at V
  have := V.longer ((bytes dict).take (dict.data.size - 65536))
  rwa [List.take_append_drop] at this
theorem with_short (S : shortFor dst b a.len) (z : b.data.size = a.data.size + src.data.size) : short dst src := by
  have S : dst.data.size < Lz4.Enc.bound (b.data.size - a.len.toInt.toNat) := S
  rw [len64, Int.toNat_natCast, z, Nat.add_sub_cancel_left] at S; exact S
theorem with_none (z : dict.len = 0) (B : block dst src n) : blockWith dst src dict n := by
  have e : bytes dict = [] := List.eq_nil_of_length_eq_zero (by rw [bytes_len]; exact size_of_len z)
  refine ⟨?_, B.2⟩
  rw [e]; exact B.1
theorem cut_size (h : 65536 < dict.len) (z : (a.data.size : Int) = Int64.toInt dict.len - (dict.len - 65536).toInt) : a.data.size = 65536 := by
  have h := lt64.1 h
  have c : (65536 : Int64).toInt = 65536 := rfl
  have m := dict.len.toInt_lt
  have L := len64 dict
  have s : (dict.len - 65536).toInt = dict.data.size - 65536 := by rw [sub64, c, L] <;> rw [c, L] <;> omega
  omega
theorem large_some (h : ¬ v.large.isNone = true) : ¬ v.large = none := fun z => h (by rw [z]; rfl)
theorem big_src (h : 2147418111 < src.len) : (2147418111 : Int) < src.data.size := by have h := lt64.1 h; rwa [len64] at h
theorem max_src (h : ¬ 2147418111 < src.len) : src.data.size ≤ 2147418111 := by
  have h := mt lt64.2 h
  rw [len64, show (2147418111 : Int64).toInt = 2147418111 from rfl] at h; omega
end
theorem CompressorHC.zero : readyHC (some {}) ∧ readyDictHC (some {}) :=
  ⟨⟨some_ne, ⟨zeros_len _, zeros_len _, rfl, fun _ => zeros_entry rfl⟩, nofun⟩, nofun⟩
theorem CompressorHC.CompressBlockWithDict.correct : CompressorHC.CompressBlockWithDict.spec := by
  intro c src dst dict depth
  vcgen [CompressorHC.CompressBlockWithDict]
  all_goals clear_lets
  tidy
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals (try dsimp only at *)
  all_goals (try simp only [Option.getD_some, zero64, eq_self, true_and, true_implies, not_true_eq_false, false_or] at *)
  all_goals (try with_reducible first
    | assumption
    | exact some_ne
    | exact large_some ⟪_⟫
    | exact .inr (big_src ⟪_⟫)
    | exact Int.le_refl _
    | exact hc_ne ⟪_⟫
    | exact hc_dict ⟪_⟫ ⟪_⟫
    | exact holds_ne ⟪_⟫)
  -- Without a dictionary.
  all_goals (try with_reducible first
    | exact ⟪¬ _ = none → Int64.toInt _ = 0⟫ ⟪_⟫
    | exact with_none ⟪_⟫ (⟪(0 : Int) < _ → block _ _ _⟫ ⟪_⟫)
    | exact ⟪_ ≤ (0 : Int) → short _ _⟫ ⟪_⟫)
  all_goals (try (have H := ⟪¬ _ = none → short _ _ ∨ _⟫ ⟪_⟫; first | exact H | exact H.imp id (by omega)))
  -- The dictionary's last 64 KiB.
  all_goals (try have T := last_cut ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try have T := last_all ⟪_⟫)
  all_goals (try have z := cut_size ⟪_⟫ ⟪_⟫)
  all_goals (try have z := size_pos ⟪¬ Slice.len dict = 0⟫)
  all_goals (try have T2 := T.2)
  all_goals (try have m := max_src ⟪_⟫)
  all_goals (try (have Q := append_empty (by first | exact ⟪(_ : Int) = 0 - 0⟫) ⟪_⟫ ⟪∀ k : Nat, _ = ite _ _ _⟫; subst Q))
  all_goals (try with_reducible first
    | exact hc_buf ⟪_⟫ ⟪_⟫ _ _ _
    | exact hc_after ⟪_⟫ ⟪_⟫ _
    | exact with_dict T (⟪(0 : Int) < _ → blockFor _ _ _ _⟫ ⟪_⟫) ⟪_⟫ ⟪_⟫
    | exact with_short (⟪_ ≤ (0 : Int) → shortFor _ _ _⟫ ⟪_⟫) ⟪_⟫
    | exact .inl (with_short (⟪_ ∨ _ → shortFor _ _ _⟫ (.inl ⟪_⟫)) ⟪_⟫))
  all_goals (try exact sound_dict ⟪_⟫ ⟪_⟫ ⟪_⟫ (by omega) (by omega))
  all_goals (try exact fits_i32 (by omega))
  all_goals (try have C := cut_len ⟪_⟫)
  all_goals (try with_reducible first | exact C.1 | exact C.2)
  all_goals (try omega)
  all_goals (try (rw [len64]; first | exact C.2 | omega))
  -- An error is not nil.
  all_goals (rename _ = none => e; exact nomatch e)
go_spec CompressorHC.CompressBlockWithDict.correct
end internal.lz4block
