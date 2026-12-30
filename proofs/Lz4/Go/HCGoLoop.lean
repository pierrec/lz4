import Lz4.Go.DictInit
import Lz4.Go.HCGo
/-! # `nextGo`: its loops -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block
set_option maxHeartbeats 64000000
set_option experimental.vcgen true
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t0 t : Option (hcTables T)} {src : Slice UInt8} {seqs seqs1 seqs' : Slice hcSeq} {fr0 fr si0 si low0 low sn longest0 longest n best back off next e : Int64} {u : UInt32}
/-- What holds before each turn of the loop around the others. -/
structure Turn (t0 t : Option (hcTables T)) (src : Slice UInt8) (seqs seqs1 : Slice hcSeq) (fr si0 si low0 low sn longest n : Int64) : Prop where
  H : Here src si low sn longest
  F : HcGo.Fits T src.data.size
  S : sound t src fr
  K : keepsStart t t0
  z : (seqs1.data.size : Int) = seqs.data.size
  n0 : 0 ≤ n.toInt
  n1 : n.toInt < seqs1.data.size
  n2 : (n + 1).toInt = n.toInt + 1
  only : longest.toInt ≠ 3 → (seqs.data.size : Int) = 1 ∧ si.toInt = si0.toInt
  le : fr.toInt ≤ si.toInt
  ge : si0.toInt ≤ si.toInt
  U : upTo src seqs1 n low0 longest si low
theorem turn_of (P : (((((((sound t0 src fr0 ∧ wide t0 src) ∧ fr0.toInt ≤ si0.toInt) ∧ 0 ≤ low0.toInt) ∧ low0.toInt ≤ si0.toInt) ∧ si0.toInt < sn.toInt) ∧ sn.toInt + 14 ≤ (src.data.size : Int)) ∧ (src.data.size : Int) ≤ 2147483647) ∧
      ((3 ≤ longest0.toInt ∧ low0.toInt + longest0.toInt + 5 ≤ (src.data.size : Int)) ∧ 1 ≤ (seqs.data.size : Int)) ∧ (¬ longest0.toInt = 3 → (seqs.data.size : Int) = 1))
    (I : ((((sound t src fr ∧ keepsStart t t0) ∧ (seqs1.data.size : Int) = seqs.data.size) ∧ 0 ≤ n.toInt) ∧ n.toInt < (seqs1.data.size : Int)) ∧
      ((((((fr.toInt ≤ si.toInt ∧ si0.toInt ≤ si.toInt) ∧ si.toInt < sn.toInt) ∧ 0 ≤ low.toInt) ∧ low.toInt ≤ si.toInt) ∧ longest.toInt = longest0.toInt) ∧ low.toInt + longest.toInt + 5 ≤ (src.data.size : Int)) ∧
      (¬ longest.toInt = 3 → si.toInt = si0.toInt) ∧ upTo src seqs1 n low0 longest si low) : longest = longest0 ∧ Turn t0 t src seqs seqs1 fr si0 si low0 low sn longest n := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩, ⟨⟨p9, p10⟩, p11⟩, p12⟩ := P
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, ⟨⟨⟨⟨⟨⟨i6, i7⟩, i8⟩, i9⟩, i10⟩, i11⟩, i12⟩, i13, i14⟩ := I
  have := seqs1.size_lt
  exact ⟨Int64.toInt_inj.1 i11, ⟨p8, i9, i10, i8, p7, by omega, i12⟩, p2, i1, i2, i3, i4, i5, by rw [add64, num1] <;> rw [num1] <;> omega, fun h => ⟨p12 (by omega), i13 h⟩, i6, i7, i14⟩
theorem Turn.again (X : Turn t0 t src seqs seqs1 fr si0 si low0 low sn longest n) (C : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt) (z : seqs'.data.size = seqs1.data.size)
    (h : ¬ (n + 1 = seqs'.len ∨ sn ≤ si - back + best)) :
    longest.toInt = 3 ∧ (n + 1).toInt < seqs'.data.size ∧ (si - back + best).toInt < sn.toInt ∧ (max (si + 1) (si - back + best - 65536)).toInt ≤ (si - back + best).toInt ∧ si.toInt + 1 ≤ (max (si + 1) (si - back + best - 65536)).toInt := by
  have := X.H.z; have := X.H.l0; have := X.H.l1; have := X.H.l2; have := X.H.l3; have := X.z; have := X.n0; have := X.n1; have n2 := X.n2
  obtain ⟨g1, g2, g3, g4, g5⟩ := goes_on X.H C
  have h1 : ¬ (n + 1).toInt = seqs'.data.size := fun e => h (.inl (Int64.toInt_inj.1 (e.trans (Slice.toInt_len seqs').symm)))
  have h2 : ¬ sn.toInt ≤ (si - back + best).toInt := fun e => h (.inr (le64.2 e))
  have m := max64 (a := si + 1) (b := si - back + best) (by omega)
  refine ⟨Classical.byContradiction fun c => ?_, by omega, by omega, by omega, by omega⟩
  have := (X.only c).1; omega
end
theorem hcTables.nextGo.correct : hcTables.nextGo.spec := by
  intro T _ _ _ t src seqs start si low sn longest depth
  vcgen +jp [hcTables.nextGo, newSrcReader, srcReader.load64, srcReader.load32, -Bits.TrailingZeros64.correct, TrailingZeros64_first]
  all_goals (try with_reducible exact same_refl _)
  all_goals (try with_reducible exact some_ne)
  all_goals clear_lets
  all_goals go_zeta
  all_goals (try with_reducible assumption)
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_prop_eq_and, eq_self, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, false_implies, reduceCtorEq, true_implies, and_true, true_and, same, cast_nat] at *)
  all_goals (try with_reducible assumption)
  all_goals (try simp only [Option.some.injEq] at *)
  all_goals (try subst_vars)
  all_goals (try dsimp only at *)
  all_goals have P := ⟪_ ∧ (_ ∧ (¬ longest.toInt = 3 → _))⟫
  -- Before the loop.
  all_goals (try with_reducible first | exact P.1.1.1.1.1.1.1.1 | exact P.1.1.1.1.1.1.2 | exact P.1.1.1.1.1.2 | exact P.1.1.1.1.2 | exact P.1.1.1.2 | exact P.2.1.1.2 | exact Int.le_refl _ | exact up_first)
  all_goals (try (show keepsStart t t; exact rfl))
  all_goals (try (rw [i0]; omega))
  -- After it.
  all_goals (try (have R := (⟪(_ = none → _) ∧ _⟫ : (some _ = none → _) ∧ _).2; with_reducible first | part R | exact R.1.1.2 ⟪_⟫ | exact R.1.2.1.1.1 | exact R.1.2.1.1.2 | exact R.1.2.1.2 | exact R.1.2.2))
  -- In a turn.
  all_goals (try (have V := ⟪_ ∧ (_ = none → _) ∧ _ = none ∧ _⟫; have N := V.2.2.1; subst N; clear V))
  all_goals (try dsimp only at *)
  all_goals (try simp only [eq_self, and_true, true_and, true_implies] at *)
  all_goals (try with_reducible exact True.intro)
  all_goals (try with_reducible assumption)
  all_goals (try (have V := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ _ ∧ _ ∧ upTo _ _ _ _ _ _ _⟫; have I := V.2; have E := V.1; clear V))
  all_goals (try (obtain ⟨EL, X⟩ := turn_of P I; subst EL))
  all_goals (try with_reducible first | exact X.S | exact X.K | exact X.le | exact X.n0 | exact X.n1)
  all_goals (try with_reducible exact (⟪_ ∧ False⟫).2.elim)
  -- Adding positions.
  all_goals (try with_reducible (have AL := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ (sound _ _ _ ∧ keepsStart _ _) ∧ _ ≤ _⟫; have AS := AL.2.1.1; have AK := AL.2.1.2; have AF := AL.2.2; have AE := AL.1; clear AL))
  all_goals (try with_reducible (have AL := ⟪((sound _ _ _ ∧ keepsStart _ _) ∧ _ ≤ _) ∧ ¬ _⟫; have AS := AL.1.1.1; have AK := AL.1.1.2; have AF := AL.1.2; have AN := AL.2; clear AL))
  all_goals (try with_reducible first | exact AS | exact AK | exact AF | exact sound_some AS | exact hash_in AS ⟨_, ⟪_⟫⟩ | part (hash_in AS ⟨_, ⟪hashes _ _⟫⟩))
  all_goals (try (have g0 := X.H.z; have g1 := X.H.l0; have g2 := X.H.l1; have g3 := X.H.l2; have g4 := X.H.l3; have g5 := X.H.l4; have g6 := X.H.l5; have g7 := X.ge; have g8 := X.z; have g9 := X.n0; have g10 := X.n1; have g11 := X.n2; have g12 := X.only))
  all_goals (try with_reducible (have LI := X.H.load (p := si_1) (Int.le_refl _) (by omega)))
  all_goals (try with_reducible (have p0 := sound_pos AS; have LF := X.H.load AF p0))
  all_goals (try with_reducible first | part LI.1 | part LF.1 | exact read4 ⟪_⟫ LI.2 | exact read4 ⟪_⟫ LF.2 | part (chain_in ⟨_, AS⟩ p0) | part (chain_in ⟨_, AS⟩ (Int.le_trans g1 g2)))
  all_goals (try (show keepsStart (some _) _; exact AK))
  all_goals (try with_reducible (have lf := lt64.1 ⟪from_1 < si_1⟫; have SF := stored X.F g0 AS (by omega) ⟪_⟫ ⟪_⟫ ⟪hashes _ _⟫ rfl ⟪_⟫ ⟪_⟫; have o1 := one p0 (by omega)))
  all_goals (try with_reducible exact sound_from SF.1 (by omega))
  all_goals (try with_reducible omega)
  all_goals (try (is_measure; exact measure_down AE (by dsimp only; omega)))
  all_goals (try with_reducible (have ST := stored_last X.F g0 AS AF (by omega) ⟪_⟫ ⟪_⟫ ⟪hashes _ _⟫ ⟪_⟫ ⟪_⟫))
  all_goals (try with_reducible first | exact ST.1 | exact ST.2)
  -- The first `end`.
  all_goals (try with_reducible exact leads_first)
  all_goals (try with_reducible (have EF := end_first X.H; have EI := end_in X.H (by omega) EF))
  all_goals (try with_reducible first | part EF | part EI.1 | exact read4 ⟪_⟫ (EI.2.2.trans (by rw [EI.2.1])) | exact loads_of EI.2.1 EI.2.2 ⟪_⟫ ⟪_⟫)
  -- A candidate.
  all_goals (try with_reducible (have JL := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ (walks _ _ _ ∧ leads _ _ _ _ _ _ _ _) ∧ (_ ∧ _) ∧ loadsAt _ _ _ _⟫; have JW := JL.2.1.1; have JC := JL.2.1.2; have JE : End si_1 low_1 best _ := JL.2.2.1; have JA := JL.2.2.2; have JM := JL.1; clear JL))
  all_goals (try with_reducible (have JL := ⟪(walks _ _ _ ∧ leads _ _ _ _ _ _ _ _) ∧ (_ ∧ _) ∧ loadsAt _ _ _ _⟫; have JC := JL.1.2; clear JL))
  all_goals (try with_reducible first | exact JW | exact JC | exact JE.1 | exact JE.2 | exact JA)
  all_goals (try with_reducible (have h := ⟪((0 : Int64) < _ ∧ (0 : Int64) < _) ∧ _ - _ < (65536 : Int64)⟫; have w := walked JW h.1.2 h.2 (by omega); have LS := leads_size X.H JC; have EC := end_cand X.H LS.2.1 JE (by omega) w.2.1))
  all_goals (try with_reducible first | exact walk_next X.F g0 (by omega) JW w.1 w.2.2 | part (walk_in ST.1 w.1) | part EC.1 | exact read4 ⟪_⟫ (EC.2.2.trans (by rw [EC.2.1])))
  all_goals (try (is_measure; exact measure_down JM (less1 h.1.1)))
  -- Comparing forwards.
  all_goals (try with_reducible part (same_first (cand := next) X.H rfl))
  all_goals (try with_reducible (have QL := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ (_ ∧ equal _ _ _ _) ∧ _⟫; have QS : Same src next si_1 ml _ := QL.2; have QM := QL.1; clear QL))
  all_goals (try with_reducible (have q := ⟪ml < _⟫; have QI := same_in X.H (by omega) w.2.1 rfl QS q))
  all_goals (try with_reducible first | part QI.1 | exact read8 ⟪_⟫ (by omega))
  all_goals (try with_reducible (have QN := same_next X.H (by omega) w.2.1 rfl QS q ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (Classical.not_not.1 ⟪_⟫); first | part QN.1 | (is_measure; exact measure_down QM QN.2)))
  all_goals (try with_reducible (have QN := same_stop X.H (by omega) w.2.1 rfl QS q ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; first | part QN.1 | exact .inr QN.2))
  all_goals (try with_reducible first | part QS | exact .inl (Int.not_lt.1 (mt lt64.2 ⟪_⟫)))
  -- And backwards.
  all_goals (try with_reducible part (before_first X.H w.1))
  all_goals (try with_reducible (have QT := ⟪((_ ∧ equal _ _ _ _) ∧ _) ∧ _⟫; have QS : Stop src next si_1 ml _ := QT; clear QT))
  all_goals (try with_reducible (have BL := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ equalBack _ _ _ _⟫; have BS : Before src next si_1 b _ := BL.2; have BM := BL.1; clear BL))
  all_goals (try with_reducible part BS)
  all_goals (try with_reducible part (before_in X.H w.2.1 BS ⟪_⟫).1)
  all_goals (try with_reducible exact stop_at (⟪_ ∨ _⟫ : Test _ _ _) ⟪¬ _ = true⟫)
  all_goals (try with_reducible (have T := goes (⟪_ ∨ _⟫ : Test _ _ _) ⟪¬ ¬ _ = true⟫; have BN := before_next X.H w.2.1 BS T.1 T.2; first | part BN.1 | (is_measure; exact measure_down BM BN.2)))
  -- A longer match.
  all_goals (try with_reducible (have BT := ⟪(_ ∧ equalBack _ _ _ _) ∧ _⟫; have BS : Before src next si_1 b _ := BT.1; clear BT))
  all_goals (try with_reducible (have M := better X.H JC JE JA w ⟪_⟫ ⟪_⟫ ⟪¬ ¬ _⟫ rfl QS BS ⟪¬ _ + b ≤ _⟫ ⟪¬ _⟫))
  all_goals (try with_reducible first | exact M.1 | part M.2)
  all_goals (try with_reducible (have M1 := again X.H M.1 M.2 JA ⟪_⟫; first | part M1.1 | exact M1.2))
  all_goals (try with_reducible (have M2 := end_new X.H M.1 ⟪_⟫; have M3 := end_in X.H (leads_size X.H M.1).2.1 M2; first | part M3.1 | exact read4 ⟪_⟫ (M3.2.2.trans (by rw [M3.2.1]))))
  -- What it found.
  all_goals (try with_reducible (have C := leads_of JC ⟪¬ offset = 0⟫; have G := goes_on X.H C; have zz := ⟪(Slice.data (α := hcSeq) _).size = _ ∧ _⟫))
  all_goals (try with_reducible exact finds_more X.H C X.U g9 g10 g11 zz.1 zz.2)
  all_goals (try with_reducible (have h := ⟪¬ (n + 1 = _ ∨ _)⟫; have N := X.again C zz.1 h))
  all_goals (try with_reducible first | exact N.2.1 | exact N.2.2.1 | exact N.2.2.2.1 | exact sound_from ST.1 N.2.2.2.2 | exact up_more X.H C X.U g9 g10 g11 zz.1 zz.2 N.1)
  all_goals (try rw [i3])
  all_goals (try exact absurd i3 ⟪¬ Int64.toInt 3 = 3⟫)
  all_goals (try with_reducible omega)
  all_goals (try (is_measure; exact measure_down E (by dsimp only; omega)))
  -- No match.
  all_goals (try with_reducible exact finds_none X.H X.U g9 g10)
  all_goals (try with_reducible have K := skips X.H)
  all_goals (try with_reducible (have k1 := mt le64.2 ⟪¬ sn ≤ _⟫))
  all_goals (try with_reducible (have k2 := mt le64.2 ⟪¬ (4 : Int64) ≤ _⟫; rw [num4] at k2))
  all_goals (try with_reducible first | exact sound_from ST.1 (by omega) | exact up_later X.U (Int.le_of_lt K))
  all_goals (try with_reducible omega)
  all_goals (try (is_measure; exact measure_down E (by dsimp only; omega)))
go_spec hcTables.nextGo.correct
/-! ### `next`, where it calls `nextGo` -/
theorem finds_at {src : Slice UInt8} {seqs : Slice hcSeq} {n low longest last nxt : Int64} (F : findsTo src seqs n low longest last) (e : nxt.toInt = last.toInt + 1) : finds src seqs n low longest nxt := by
  show HcGo.Finds _ _ _ _ _ nxt.toInt
  rw [e]; exact F
theorem last_one {last si sn : Int64} (h : 0 ≤ si.toInt) (h1 : si.toInt ≤ last.toInt) (h2 : last.toInt < sn.toInt) (h3 : sn.toInt ≤ 2147483647) : (last + 1).toInt = last.toInt + 1 := one (by omega) (by omega)
theorem hcTables.nextOther.correct : hcTables.nextOther.spec := by
  intro T _ _ _ t src seqs start si low sn longest depth
  vcgen [hcTables.nextOther]
  tidy
  all_goals (try with_reducible first | assumption | omega)
  all_goals have p := sound_pos ⟪sound t src start⟫
  all_goals have m := max64 (a := start) (b := si) (by omega)
  all_goals (try with_reducible omega)
  all_goals (try (have S := ⟪sound t src start⟫; exact ⟨S.1, S.2.1, sound_mono S.2.2 (by omega)⟩))
  all_goals have e := last_one (Int.le_trans p ⟪_⟫) ⟪si.toInt ≤ _⟫ ⟪_ < sn.toInt⟫ (by omega)
  all_goals (try with_reducible omega)
  all_goals (try with_reducible exact finds_at ⟪_⟫ e)
  all_goals obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (⟪soundTo _ _ _⟫ : _ ∧ _).1
  exact sound_from ⟪_⟫ (by omega)
end internal.lz4block
