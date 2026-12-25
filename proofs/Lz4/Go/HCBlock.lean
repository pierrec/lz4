import Lz4.Go.HCLoop
import Go2Lean.Proofs.Bits
/-! # `CompressorHC.CompressBlock`

It keeps its contract if the assembly keeps its own, and `next_pre` and `next_post` say that the contract of `next`, which calls the
assembly, is the one in `Lz4/Spec/Go.lean`. -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option maxHeartbeats 64000000
set_option experimental.vcgen true
theorem recoverBlock.correct : recoverBlock.spec := by
  intro panicking e
  go_verify [recoverBlock]
go_spec recoverBlock.correct
theorem len8_pos : ∀ i < 256, 1 ≤ i → 1 ≤ (Bits.len8tab.data[i]! : UInt8).toNat := by decide +kernel
/-- `bits.Len32(x)` is not 0 if `x` is not. -/
theorem Len32_pos (x : UInt32) : ⦃ 1 ≤ x.toNat ⦄ Bits.Len32 x ⦃ fun n => 1 ≤ n.toInt ∧ n.toInt ≤ 32 ⦄ := by
  vcgen [Bits.Len32]
  all_goals go_norm
  all_goals (try subst_vars)
  all_goals (try simp only [UInt8.toNat_add] at *)
  all_goals (try omega)
  case vc15 => have := len8_pos (x.toNat % 256) (by omega) (by omega); rw [Int.toNat_natCast]; omega
  all_goals (go_table Bits.len8tab_le; omega)
theorem depths_pos : ∀ i < 9, 1 ≤ (hcDepths.data[i]!).toInt := by decide +kernel
theorem depth_ix {a : Int64} (h : 1 ≤ a.toInt ∧ a.toInt ≤ 32) : 0 ≤ (min a 9 - 1).toInt ∧ (min a 9 - 1).toInt < 9 := by
  have c9 : (9 : Int64).toInt = 9 := rfl
  have m : 1 ≤ (min a 9).toInt ∧ (min a 9).toInt ≤ 9 := by
    have l : min a 9 ≤ 9 := Std.min_le_right
    have l := le64.1 l
    rcases Std.min_eq_or (a := a) (b := (9 : Int64)) with e | e <;> rw [e] at l ⊢ <;> omega
  have e : (min a 9 - 1).toInt = (min a 9).toInt - 1 := (sub64 (by rw [i1]; omega) (by rw [i1]; omega)).trans (by rw [i1])
  omega
theorem hcDepth.correct : hcDepth.spec := by
  intro level
  vcgen [hcDepth, -Bits.Len32.correct, Len32_pos]
  all_goals go_auto
  case vc3 => exact depths_pos 8 (by decide)
  all_goals have I := depth_ix ⟪_ ∧ _⟫
  case vc6 => exact I.1
  case vc7 => exact I.2
  case vc8 => exact depths_pos _ (by omega)
go_spec hcDepth.correct
/-- After a panic, `err` is not nil. -/
theorem panicked {r : Option (Option Go2Lean.Err)} {P : Prop} (h : ¬ r = none ∧ (r.getD default = none ↔ P ∧ ¬ true = true)) (e : r.getD default = none) : False := (h.2.1 e).2 rfl
/-- Without one, it is what the function returned. -/
theorem fine {r : Option (Option Go2Lean.Err)} {P : Prop} (h : r.getD default = none ↔ (some none : Option (Option Go2Lean.Err)).getD default = none ∧ P) (p : P) (e : ¬ r.getD default = none) : False := e (h.2 ⟨rfl, p⟩)
theorem short_lost {d d' s s' : Slice UInt8} (h : short d s) (e : (d'.data.size : Int) = d.data.size) (e' : s'.data.size = s.data.size) : short d' s' := by
  have h : d.data.size < Lz4.Enc.bound s.data.size := h
  show d'.data.size < Lz4.Enc.bound s'.data.size; rw [e']; omega
theorem short_out {d s : Slice UInt8} {n an : Int64} (v : valid d s n an) (n0 : 0 ≤ n.toInt) (h : ¬ (0 ≤ n.toInt ∧ n.toInt < d.data.size)) : short d s :=
  short_valid v (le64.2 (by rw [len64]; omega))
theorem short_out_run {d s : Slice UInt8} {n an l : Int64} (v : run d s n an l) (h : ¬ (0 ≤ n.toInt ∧ n.toInt < d.data.size)) : short d s :=
  short_run v (le64.2 (by rw [len64]; have := v.1; omega))
theorem errored {r : Option (Option Go2Lean.Err)} {x : Go2Lean.Err} {P : Prop} (h : ¬ r = none ∧ (r.getD default = none ↔ (some (some x)).getD default = none ∧ P)) (e : r.getD default = none) : False := by
  simpa using (h.2.1 e).1
macro "norm" : tactic => `(tactic| (
  all_goals (try simp only [i0, i1, i2, i3, i14, i64, e12, e21, z32, lt64, le64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true,
      true_or, or_true, Slice.toInt_len, lenH, Slice.size, reduceCtorEq, eq_self, ite_true, ite_false, conv_int32_int64, cast_nat, decide_eq_true_eq, Bool.and_eq_true] at *)))
theorem usable_start {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} (h : usable (some t)) : t.start = 0 := Int64.toInt_inj.1 h.2.2.2.1
theorem e10 : ((1 : Int64) = 0) = False := by decide
theorem e01 : ((0 : Int64) = 1) = False := by decide
theorem compressBlockHC.correct : compressBlockHC.spec := by
  intro T _ _ _ t src dst level
  vcgen [compressBlockHC, -Slice.set_spec, Slice.set_panics]
  each
    all_goals go_zeta
    all_goals (try with_reducible assumption)
    all_goals (try dsimp only at *)
    all_goals (try intros)
    all_goals (try (exfalso; exact panicked ⟪¬ _ = none ∧ (_ ↔ _ ∧ ¬ true = true)⟫ ⟪Option.getD _ default = none⟫))
    all_goals (try (exfalso; exact panicked ⟪¬ _ = none ∧ (_ ↔ _ ∧ ¬ true = true)⟫ (⟪Option.getD _ default = none ∧ _⟫).1))
    all_goals (try (exfalso; exact errored ⟪¬ _ = none ∧ (_ ↔ _ ∧ _)⟫ ⟪Option.getD _ default = none⟫))
    all_goals (try (exfalso; exact errored ⟪¬ _ = none ∧ (_ ↔ _ ∧ _)⟫ (⟪Option.getD _ default = none ∧ _⟫).1))
    all_goals (try simp only [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and, ev_to, ev_below,
        same, Option.some.injEq, reduceCtorEq, eq_self, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true,
        Slice.lost_data_size, decide_eq_true_eq, Bool.and_eq_true, cast_nat] at *)
    all_goals (try intros)
    all_goals split_ands
    all_goals (try (have E := ⟪¬ Option.getD _ default = none ∨ _⟫; rcases E with E | E))
    all_goals (try (exfalso; exact fine ⟪_ ↔ _ ∧ _⟫ (by decide) E))
    all_goals (try (exfalso; have h := ⟪Option.getD _ default = none ↔ _⟫; exact E (h.2 rfl)))
    all_goals (try subst_vars)
    -- Whether a `goto matched` led here.
    all_goals (try (have J := ⟪(_ : Int64) = 0 ∨ (_ : Int64) = 1⟫; rcases J with J | J <;> subst J))
    all_goals (try exact absurd rfl ⟪¬ (1 : Int64) = 1⟫)
    all_goals (try exact absurd rfl ⟪¬ (0 : Int64) = 0⟫)
    all_goals (try simp only [eq_self, e10, e01, false_implies, true_implies, true_and, and_true] at *)
    all_goals split_ands
    all_goals (try subst_vars)
    all_goals (try (have Z := start_of ⟪sound (some _) 0⟫; simp only [Z] at *))
    all_goals (try (have Z' := start_of ⟪sound (some _) _⟫; simp only [Z'] at *))
    all_goals (try (have Z'' := usable_start ⟪usable (some _)⟫; simp only [Z''] at *))
    all_goals (try with_reducible assumption)
    all_goals (try with_reducible rfl)
    all_goals (try exact (⟪usable _⟫).1)
    all_goals (try exact sound_usable ⟪sound _ _⟫)
    all_goals (try exact usable_lost ⟪sound _ _⟫ (Slice.lost_data_size ..) (Slice.lost_data_size ..))
    all_goals (try (exfalso; exact absurd ⟪0 < Int64.toInt 0⟫ (by decide)))
    -- The last literals.
    all_goals (try have z := ⟪((Slice.data (α := UInt8) _).size : Int) ≤ 2147483647⟫)
    all_goals (first
      | (have W := written_valid ⟪written _ _ _ _⟫; have V := W.1; have N := W.2)
      | (have V := zero_of (d := dst) ⟪bounded _ _⟫; have N : 0 ≤ (0 : Int64).toInt := by decide)
      | skip)
    all_goals (try have R := ⟪run _ _ _ _ _⟫)
    all_goals (first
      | (have H := heads_run R (by omega) (fun c => ⟪¬ (255 : Int64) ≤ _⟫ c.1) (room' ⟪_⟫) ⟪_⟫ ⟪_⟫; have P := succ_pos R.1 (room' ⟪_⟫) (by omega))
      | (have H := heads_small V N (by omega) (by omega) ⟪_ < (15 : Int64)⟫ (room' ⟪_⟫) ⟪_⟫ ⟪_⟫; have P := succ_pos N (room' ⟪_⟫) (by omega))
      | skip)
    all_goals (try have O := heads_bounds H (by omega) (by omega))
    all_goals (try have B := block_copy H z (by omega) ⟪¬ _ < _⟫ P ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible first
      | exact short_lost ⟪short _ _⟫ (by rw [Slice.lost_data_size] <;> omega) (Slice.lost_data_size ..)
      | exact short_lost (short_out_run R ⟪¬ (_ ∧ _)⟫) (by rw [Slice.lost_data_size] <;> omega) (Slice.lost_data_size ..)
      | exact short_lost (short_out V N ⟪¬ (_ ∧ _)⟫) (by rw [Slice.lost_data_size] <;> omega) (Slice.lost_data_size ..))
    all_goals (try exact short_heads H (by omega) (by omega) ⟪_ < _⟫)
    all_goals (try exact B.1)
    all_goals (try exact absurd B.2 (Int.not_lt.2 ⟪_⟫))
    all_goals (try (rw [len64]; omega))
    all_goals (try omega)
    all_goals (try with_reducible exact ⟨by omega, run_next R (lt64.2 (by rw [len64]; assumption)) ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫⟩)
    all_goals (try with_reducible exact ⟨by omega, run_first V N (room' ⟪_⟫) ⟪_⟫ (by omega) (by omega) ⟪_⟫ ⟪_⟫⟩)
    all_goals (try with_reducible exact ⟨⟨by omega, rfl⟩, run_next R (lt64.2 (by rw [len64]; assumption)) ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫⟩)
    all_goals (try with_reducible exact ⟨⟨by omega, rfl⟩, run_first V N (room' ⟪_⟫) ⟪_⟫ (by omega) (by omega) ⟪_⟫ ⟪_⟫⟩)
    all_goals (try (exact left_down ⟪(255 : Int64) ≤ _⟫; done))
    -- The matches.
    norm
    all_goals split_ands
    all_goals (try (have L := ⟪(_ : Int64) = 1 ∨ (_ : Int64) = 2⟫; rcases L with L | L <;> subst L))
    norm
    all_goals (try with_reducible exact short_cap0 ⟪bounded _ _⟫ ⟪((Slice.data (α := UInt8) dst).size : Int) < _⟫ (by omega))
    all_goals (try intros)
    all_goals (repeat' with_reducible apply And.intro)
    all_goals split_ands
    all_goals mp_all
    all_goals split_ands
    all_goals (try subst_vars)
    all_goals (try with_reducible assumption)
    all_goals (try with_reducible rfl)
    all_goals (try have S := sn_len' ⟪((Slice.data (α := UInt8) _).size : Int) ≤ 2147483647⟫)
    all_goals (try omega)
    all_goals (try (have W := two_nums ⟪atSearch2 _ _ _ _ _⟫; have N1 := W.2.1; have W0 := W.1.all; have W1 := W.2.1.all))
    all_goals (try (have W := three_nums ⟪atSearch3 _ _ _ _ _⟫; have W0 := W.1.all; have W1 := W.2.1.all))
    all_goals (try have E := ends_at ⟪Int64.toInt _ = Int32.toInt (hcSeq.pos _) + Int32.toInt (hcSeq.mLen _)⟫ N1)
    all_goals (try (have T := three ⟪atSearch3 _ _ _ _ _⟫ ⟪isAfter _ _ _⟫; have T0 := T.n.all; have T1 := T.a; have T2 := T.gap; have T3 := T.st))
    all_goals (try have E := ends_at ⟪Int64.toInt _ = Int32.toInt (hcSeq.pos _) + Int32.toInt (hcSeq.mLen _)⟫ T.n)
    all_goals (try (have U := T.until ⟪isUntil _ _ _⟫; have NU := U.1; have U0 := U.1.all))
    all_goals (try have En := ends_one ⟪ends (Slice.ofList [_] _) _ _⟫)
    all_goals (try have En := ends_two ⟪ends (Slice.ofList [_, _] _) _ _⟫)
    all_goals (try have V0 := written_an ⟪written _ _ _ _⟫)
    all_goals split_ands
    all_goals (try omega)
    all_goals (try with_reducible assumption)
    all_goals (try with_reducible first
      | exact written0
      | exact Int.le_refl _
      | exact two_top ⟪found _ _ _ _ _⟫
      | (refine todo_one ?_ T.n1 T.a _; assumption)
      | (refine todo_one ?_ N1 (by omega) _; assumption)
      | (refine todo_one ?_ NU (by omega) _; assumption)
      | (refine todo_two ?_ NU (by omega) T.n (by omega) _; assumption))
    all_goals (try have Z := ⟪((Slice.data (α := UInt8) _).size : Int) ≤ 2147483647⟫)
    all_goals (try have F := ⟪found _ _ (conv _) (conv _) _⟫)
    all_goals (try first
      | exact T.left Z F ⟪_⟫
      | exact T.on Z F ⟪_⟫ (by omega) (by omega) ⟪_⟫ En
      | (have J := T.right Z F ⟪_⟫ ⟪_⟫ En; (repeat' split at J) <;> first | with_reducible exact J | with_reducible contradiction)
      | (have J := two_step ⟪atSearch2 _ _ _ _ _⟫ Z F (by omega) (by omega)
         (repeat' split at J) <;> first | with_reducible exact J | with_reducible contradiction | exact absurd ⟨⟪_⟫, ⟪_⟫⟩ ⟪¬ (_ ∧ _)⟫))
    all_goals (try with_reducible first
      | exact sound_usable ⟪sound _ _⟫
      | exact short_lost ⟪short _ _⟫ (by rw [Slice.lost_data_size] <;> omega) (Slice.lost_data_size ..))
    all_goals (try have Q := same_spliced ⟪((Slice.data (α := hcSeq) _).size : Int) = (Slice.data (α := hcSeq) _).size⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; subst Q)
    all_goals (try first
      | (refine todo_list' ?_ ⟪finds _ _ _ _ _ _⟫ (by omega) (by omega) ⟪_⟫ ⟪_⟫; with_reducible assumption)
      | (have F := ⟪finds _ _ _ _ _ _⟫; exact ends_list' ⟪written _ _ _ _⟫ F (by omega) (by omega) (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
      | (simp [Slice.ofList]; done)
      | exact ⟪sound _ _⟫.1
      | exact (⟪wide _ _⟫ : HcGo.Fits _ _)
      | with_reducible rfl
      | (rw [sub_zero64, len64]; omega)
      | exact run_next R (lt64.2 (by rw [len64]; assumption)) (le64.2 ⟪_⟫) (by omega) ⟪_⟫ ⟪_⟫
      | exact run_first V N (room' ⟪_⟫) (mt lt64.1 ⟪_⟫) (by omega) (by omega) ⟪_⟫ ⟪_⟫)
go_spec compressBlockHC.correct
/-! ### `CompressorHC.CompressBlock` -/
open Bridge (bytes bytes_len)
open HcGo (entry tabs)
theorem fits_i32 {n : Nat} (h : n ≤ 2147483647) : HcGo.Fits Int32 n := fun p hp => by
  show (Int32.ofInt p).toInt = p
  rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem fits_u16 {n : Nat} (h : n ≤ 65536) : HcGo.Fits UInt16 n := fun p hp => by
  show ((UInt16.ofInt p).toNat : Int) = p
  have e : (UInt16.ofInt p).toNat = ((p : Int) % 65536).toNat := by simp [UInt16.ofInt, UInt16.toNat_ofNat']; omega
  rw [e]; omega
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {h : Slice T}
/-- Tables that hold no position, whatever is in `chainTable`. -/
theorem sound_zero (a : t.hashTable.data.size = 65536) (b : t.chainTable.data.size = 65536) (s : t.start = 0) (z : ∀ h : Nat, entry t.hashTable.data[h]! = 0) :
    sound (some t) 0 :=
  ⟨by simp, s, a, b, Int.le_refl _, fun _ => False, fun _ h => h.elim, fun h _ => .inl (z h), fun _ h => h.elim⟩
omit [DecidableEq T] in
theorem zeros_entry {x : T} (e : entry x = 0) (d : entry (default : T) = 0) (i : Nat) : entry (Slice.ofList (List.replicate 65536 x)).data[i]! = 0 := by
  rw [Slice.ofList_replicate_getElem!]; split
  · exact e
  · exact d
end
theorem zeros_len {T : Type} [Inhabited T] (x : T) : (Slice.ofList (List.replicate 65536 x)).data.size = 65536 := Slice.ofList_replicate_data_size _ _ _
section
variable {v : CompressorHC} {t : Option (hcTables UInt16)} {l : Option (hcTables Int32)} {b : Bool}
theorem start_zero {x : Int64} (h : x.toInt = 0) : x = 0 := Int64.toInt_inj.1 h
theorem sound_small_zero (R : readyHC (some v)) : sound (some { v.small with hashTable := Slice.ofList (List.replicate 65536 0) }) 0 :=
  sound_zero (zeros_len _) R.2.1.2.1 (start_zero R.2.1.2.2.1) (zeros_entry rfl rfl)
theorem sound_small (R : readyHC (some v)) (c : ¬ v.smallDirty = true) : sound (some v.small) 0 :=
  sound_zero R.2.1.1 R.2.1.2.1 (start_zero R.2.1.2.2.1) (R.2.1.2.2.2 (by simpa using c))
theorem ready_small (R : readyHC (some v)) (u : usable t) : readyHC (some { v with small := t.getD default, smallDirty := true }) :=
  ⟨Option.some_ne_none _, ⟨u.2.1, u.2.2.1, u.2.2.2.1, nofun⟩, R.2.2⟩
theorem ready_large (R : readyHC (some v)) (u : usable l) : readyHC (some { v with large := l, largeDirty := true }) :=
  ⟨Option.some_ne_none _, R.2.1, fun t e => by have e : l = some t := e; subst e; exact ⟨u.2.1, u.2.2.1, rfl, nofun⟩⟩
theorem sound_large {t : hcTables Int32} (R : readyHC (some v)) (e : v.large = some t) (c : ¬ v.largeDirty = true) : sound (some { t with start := 0 }) 0 :=
  have ⟨a, b, _, z⟩ := R.2.2 t e
  sound_zero a b rfl (z (by simpa using c))
theorem sound_large_zero {t : hcTables Int32} (R : readyHC (some v)) (e : v.large = some t) :
    sound (some { t with hashTable := Slice.ofList (List.replicate 65536 0), start := 0 }) 0 :=
  sound_zero (zeros_len _) (R.2.2 t e).2.1 rfl (zeros_entry rfl rfl)
theorem sound_new : sound (some ({} : hcTables Int32)) 0 :=
  sound_zero (zeros_len _) (zeros_len _) rfl (zeros_entry rfl rfl)
end
theorem i65536 : (65536 : Int64).toInt = 65536 := rfl
theorem i2147483647 : (2147483647 : Int64).toInt = 2147483647 := rfl
theorem CompressorHC.CompressBlock.correct : CompressorHC.CompressBlock.spec := by
  intro c src dst depth
  vcgen [CompressorHC.CompressBlock]
  all_goals go_zeta
  all_goals (try simp only [Option.some.injEq] at *)
  tidy
  all_goals (try dsimp only at *)
  all_goals (try simp only [eq_self, true_and, true_implies, le64, lt64, len64, i65536, i2147483647] at *)
  all_goals have R := ⟪readyHC _⟫
  all_goals (try exact R.1)
  all_goals (try with_reducible assumption)
  all_goals (try (rename _ = none => e; exact nomatch e))
  all_goals (try omega)
  all_goals (try exact ⟪_ → same _ _⟫ rfl)
  all_goals (try exact ⟪0 < Int64.toInt _ → _⟫ (by omega))
  all_goals (try exact ⟪_ ∨ Int64.toInt _ ≤ 0 → _⟫ (.inr (by omega)))
  all_goals (try exact .inl (⟪¬ _ = none ∨ _ → short _ _⟫ (.inl ⟪_⟫)))
  all_goals (try (right; omega))
  all_goals (try first | exact fits_u16 (by omega) | exact fits_i32 (by omega) | exact Option.some_ne_none _)
  all_goals (try first
    | exact fun e => ⟪¬ Option.isNone _ = true⟫ (by rw [e]; rfl)
    | exact sound_small_zero R
    | exact sound_small R ⟪_⟫
    | exact ready_small R ⟪usable _⟫
    | exact ready_large R ⟪usable _⟫)
  all_goals (try cases ⟪some _ = some _⟫)
  · exact sound_new
  · have H := sound_large_zero R ⟪CompressorHC.large _ = some _⟫; exact H
  · exact sound_large R ⟪_⟫ ⟪_⟫
go_spec CompressorHC.CompressBlock.correct
/-! ### `next`'s contract, from what is proved of the assembly -/
open Bridge (bytes bytes_len)
section
open Lz4.Hc (Match Matches Tabs Found Vars)
open HcGo (entry tabs)
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T]
def nats (a : Slice T) : List Nat := a.data.toList.map entry
/-- A match as the assembly writes it, in unsigned words. -/
def word (s : hcSeq) : Match := ⟨s.pos.toUInt32.toNat, s.mLen.toUInt32.toNat, s.offset.toUInt32.toNat⟩
def hcVars (src : Slice UInt8) (t : hcTables T) (seqs : Slice hcSeq) : Vars := ⟨bytes src, nats t.hashTable, nats t.chainTable, seqs.data.toList.map word⟩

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

theorem fits16 {n : Nat} (h : HcGo.Fits UInt16 n) : n ≤ 65536 := by
  apply Nat.le_of_not_lt; intro c
  exact absurd (h 65536 c) (by decide)

/-- `next` asks for what the assembly asks for, with `from = max(from, si-winSize)`. `w` is 2 for `uint16`, where
`fits16` gives `hw` from `wide`, and 4 for `int32`. -/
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
theorem word_eq {s : hcSeq} (o : (word s).Ok (bytes src)) (h : (src.data.size : Int) ≤ 2147483647) : HcGo.Pos (triple s) ∧ HcGo.M (triple s) = word s := by
  have h1 : 4 ≤ s.mLen.toUInt32.toNat := o.len
  have h2 : s.offset.toUInt32.toNat ≤ 65535 := o.off2
  have h3 : s.pos.toUInt32.toNat + s.mLen.toUInt32.toNat + 5 ≤ (bytes src).length := o.end_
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
  have s1 : bytes src' = bytes src := s1
  have s2 : t'.hashTable.data.size = 65536 := by simpa [hcVars, nats, show t.hashTable.data.size = 65536 from a] using s2
  have s3 : t'.chainTable.data.size = 65536 := by simpa [hcVars, nats, show t.chainTable.data.size = 65536 from b] using s3
  have s4 : seqs'.data.size = seqs.data.size := by simpa [hcVars] using s4
  obtain ⟨g1, g2, g3, ⟨S, g4⟩, g5, g6, z, g7, g8⟩ := F
  dsimp only at g1 g2 g3 g4 g5 g6 g7 g8
  rw [tabs_ok s2 s3] at g4
  have M : (hcVars src t seqs).seqs.length = seqs.data.size := by simp [hcVars]
  rw [M] at kl g8
  have F0 : (hcVars src t seqs).src = bytes src := rfl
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
  · show HcGo.Finds (bytes src') ((seqs'.data.toList.map triple).take n.toInt.toNat) seqs'.data.size low.toInt longest.toInt nxt.toInt
    rw [E, L, s1]
    refine ⟨fun m hm => ?_, z, by rw [R]; exact g7, fun h => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
      have ⟨p, q⟩ := O s hs
      have ⟨r1, r2⟩ := g6 _ (List.mem_map_of_mem hs)
      rw [q]; exact ⟨p, r1, by omega⟩
    · have := g8 (by rw [List.length_map] at h ⊢; omega)
      omega
end
end internal.lz4block

#print axioms internal.lz4block.CompressorHC.CompressBlock.correct
#print axioms internal.lz4block.next_pre
#print axioms internal.lz4block.next_post
