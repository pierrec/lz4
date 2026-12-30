import Lz4.Go.DictInit
import Lz4.Go.FastGoSeq
/-! # `compressBlockCoreGo`: its loop -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len bytes_set)
namespace internal.lz4block
set_option maxHeartbeats 64000000
set_option experimental.vcgen true
theorem and11 {A B C : Prop} (h : (A ∧ B) ∧ C) : A := h.1.1
theorem and12 {A B C : Prop} (h : (A ∧ B) ∧ C) : B := h.1.2
theorem no_bits' {x y : UInt64} (h : x ^^^ y = 0) (i : Nat) : (x ^^^ y).toNat.testBit i = false := by rw [h]; exact Nat.zero_testBit i
theorem of_put {P : Prop} {o a : Slice UInt8} {z : Int} (h : o.data.size = a.data.size ∧ P) (l : z < (a.data.size : Int)) : z < (o.data.size : Int) := by rw [h.1]; exact l
theorem compressBlockCoreGo.correct : compressBlockCoreGo.spec := by
  intro dst src table inUse
  vcgen +jp [compressBlockCoreGo, newSrcReader, srcReader.load64, srcReader.load32, get_go, put_go, -Bits.TrailingZeros64.correct, TrailingZeros64_low]
  all_goals (try with_reducible exact same_refl _)
  all_goals (try with_reducible exact some_ne)
  all_goals clear_lets
  all_goals go_zeta
  all_goals (try with_reducible assumption)
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_prop_eq_and, eq_self, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, false_implies, reduceCtorEq, true_implies, and_true, true_and, same, cast_nat] at *)
  all_goals (try with_reducible assumption)
  all_goals have P := ⟪_ ∧ unset inUse⟫
  -- Before the loop.
  all_goals (try with_reducible first
    | exact P.1.2 | exact unset_ne P.2 | exact holds_start P.1.2 (.inl P.2) | exact valid_zero)
  all_goals (try (rw [zero64]; omega))
  all_goals (try (have p := P.1.1; have l := le64.1 ⟪src.len - 14 ≤ 0⟫; rw [sn_len (src := src) (by omega), zero64] at l; omega))
  all_goals (try (have n := ⟪0 ≤ Int64.toInt (-1)⟫; exact absurd n (by decide)))
  -- After it.
  all_goals (try (have R := ⟪_ = some _⟫; subst R; dsimp only at *))
  all_goals (try (have W := (⟪_ ∧ (_ ∧ (_ → short _ _) ∧ (_ → valid _ _ _ _ _))⟫).2; with_reducible first | exact W.1.1.1 | exact W.1.1.2 | exact W.1.2 | exact W.2.1 ⟪_⟫ | exact W.2.2 ⟪_⟫))
  all_goals (try (have W := (⟪(_ = none → _ ∧ holds _ _ _ _ _ _ _ ∧ _) ∧ _⟫).1 ⟪_⟫; with_reducible first | exact W.1.1.1 | exact W.1.1.2 | exact W.1.2 | exact (valid_of W.2.1).1 | exact absurd (valid_of W.2.1).2.1 (Int.not_le.2 ⟪_⟫)))
  all_goals (try (have V := ⟪_ ∧ (_ = none → _) ∧ _ = none ∧ _⟫; have N := V.2.2.1; have I := V.2.1 N; have E := V.1; subst N; clear V))
  all_goals (try dsimp only at *)
  all_goals (try simp only [eq_self, and_true, true_and, true_implies] at *)
  all_goals (try with_reducible exact True.intro)
  all_goals (try have X := top P I ⟪_ < src.len - 14⟫)
  all_goals (try (have L := plus X; have x1 := X.a0; have x2 := X.le; have x3 := X.l; have x4 := X.z; have x5 := X.S))
  all_goals (try with_reducible first | exact X.A.1 | exact X.A.2 | exact and11 ⟪_⟫ | exact and12 ⟪_⟫ | exact X.zd | exact I.1.1.1 | exact I.1.1.2 | exact I.1.2 | exact I.2.1 | exact I.2.2)
  all_goals (try with_reducible omega)
  -- A candidate, or none.
  all_goals (try with_reducible (have c := ⟪¬ ((_ - _ : Int64) ≤ 0 ∨ (65536 : Int64) ≤ _ - _)⟫; have G := near c ⟪_⟫ X.T (by omega) (by omega) (by omega); omega))
  all_goals (try with_reducible (have c := ⟪¬ ((_ - _ : Int64) ≤ 0 ∨ (65536 : Int64) ≤ _ - _)⟫; have G := near3 X ⟪_⟫ ⟪_⟫ c ⟪_⟫; omega))
  all_goals (try with_reducible (have C := leap rfl X (⟪Stored _ _ (_ + 1 + 1) _ _⟫).1 (three X ⟪_⟫ ⟪_⟫ ⟪_⟫); first | exact C.1 | exact C.2.1 | (is_measure; exact measure_down E C.2.2)))
  -- Where a match starts.
  all_goals (try with_reducible have H := hit X ⟪Cut src _ _ 8⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible first | exact H.2.1.1 | exact H.2.1.2)
  all_goals (try with_reducible (have z' : (src.data.size : Int) < 281474976710656 := by omega))
  all_goals (try with_reducible (have C := back_first x5 z' x1 H.1; part C))
  all_goals (try with_reducible (have J := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ (_ ∧ 0 ≤ Int64.toInt _ + 1) ∧ (_ ∧ repeats _ _ _ _)⟫; have K : Back src anchor _ _ _ _ _ _ := J.2))
  all_goals (try with_reducible exact K.2.2)
  all_goals (try with_reducible (have C := back_in z' x5 x1 H.1.o1 K ⟪_⟫; part C))
  all_goals (try (rcases (⟪(_ ∧ _) ∨ (¬ _ ∧ _ = false)⟫) with ⟨g, _, _, e⟩ | ⟨g, e⟩ <;> subst e))
  all_goals (try exact absurd (rfl : false = false) (by simpa using ⟪¬ ¬ false = true⟫))
  all_goals (try exact fun h => g h.1)
  all_goals (try (have n := ⟪¬ decide _ = true⟫; exact fun h => n (decide_eq_true h.2)))
  all_goals (try (have C := back_next z' x5 x1 H.1.o1 H.1.l K g (of_decide_eq_true (Classical.not_not.1 ⟪¬ ¬ decide _ = true⟫)); with_reducible first | part C.1 | (is_measure; exact measure_down J.1 C.2)))
  all_goals (try with_reducible (have K0 := ⟪(_ ∧ 0 ≤ Int64.toInt _ + 1) ∧ (_ ∧ repeats _ _ _ _) ∧ _⟫; have K : Back src anchor _ _ _ _ _ _ := ⟨K0.1, K0.2.1⟩))
  all_goals (try with_reducible have FF := fwd_first z' x5 x1 H.1.l K)
  all_goals (try with_reducible part FF.1)
  -- Where it ends.
  all_goals (try with_reducible (have k1 := K.1.1.1.1.1; have k2 := K.1.1.2; have k3 := K.1.2; have k4 := FF.2; have k5 := H.1.o1; have k6 := H.1.o2))
  all_goals (try with_reducible (have JF := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ repeatsTo _ _ _ _⟫; have FL := JF.2))
  all_goals (try with_reducible part FL)
  all_goals (try with_reducible have W := fwd_in z' x5 (by omega) H.1.o1 (by omega) FL ⟪_⟫)
  all_goals (try with_reducible omega)
  all_goals (try (is_measure; exact measure_down JF.1 (by first | omega | (dsimp only; omega))))
  all_goals (try with_reducible (have C := fwd_add (n := 8) z' x5 (by omega) H.1.o1 (by omega) FL ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (Nat.le_refl _) W.1.2.1 (fun i _ => no_bits' ⟪_⟫ i); part C))
  all_goals (try with_reducible (have T := ⟪0 ≤ Int64.toInt _ ∧ Int64.toInt _ < 64 ∧ _⟫; have a := add_shr3 W.1.1 (by omega) T.2.1 T.1))
  all_goals (try (is_measure; exact measure_down JF.1 (by first | omega | (dsimp only; omega))))
  all_goals (try with_reducible (have C := fwd_add z' x5 (by omega) H.1.o1 (by omega) FL ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (by omega) a (low_bits T.2.2); part C))
  -- What it writes: the token and the length of the literals.
  all_goals (try with_reducible (have F := ⟪((_ ∧ _) ∧ _) ∧ repeatsTo _ _ _ _⟫; have Q := sq X H.1 K F))
  all_goals (try with_reducible have T := ⟪Tok _ _⟫)
  all_goals (try with_reducible exact Q.no_token ⟪_⟫ Q.zd)
  all_goals (try with_reducible exact Q.d0)
  all_goals (try with_reducible exact (Q.next ⟪_⟫).1)
  all_goals (try with_reducible (have C := Q.lit_first ⟪_⟫ T ⟪_⟫ ⟪_⟫; part C))
  all_goals (try with_reducible have JL := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ literalRun _ _ _ _ _ _ _⟫)
  all_goals (try with_reducible part JL.2)
  all_goals (try with_reducible (have h := ⟪(255 : Int64) ≤ _ ∧ _ < Slice.len _⟫; have C := Q.lit_next JL.2.1 JL.2.2 h ⟪_⟫; first | part C | (is_measure; exact measure_down JL.1 (less255 h.1))))
  all_goals (try with_reducible (have h := ⟪(255 : Int64) ≤ _ ∧ _ < Slice.len _⟫; have C := lt_in (lit_pos JL.2.2) h.2; part C))
  all_goals (try with_reducible have RL := ⟪(_ ∧ literalRun _ _ _ _ _ _ _) ∧ ¬ _⟫)
  all_goals (try with_reducible first | exact RL.1.1 | exact Q.no_lit RL.1.1 RL.1.2 ⟪_⟫ | part (run_in (lit_pos RL.1.2) ⟪_⟫))
  -- The literals and the offset.
  all_goals (try (have N := ⟪_ = none ∧ (_ ∨ _)⟫; have D1 := N.2; have N1 := N.1; clear N; subst N1; try dsimp only at *))
  all_goals (try simp only [eq_self, and_true, true_and] at *)
  all_goals (try with_reducible exact True.intro)
  all_goals (try with_reducible have H1 := Q.hdr_of ⟪_⟫ T D1)
  all_goals (try with_reducible first | exact H1.1.2.2 | exact Q.no_copy H1 ⟪_⟫ rfl | exact (Q.cut H1 ⟪_⟫).1.2.1 | exact (Q.cut H1 ⟪_⟫).1.2.2 | part (Q.cut H1 ⟪_⟫))
  all_goals (try with_reducible (have cp := ⟪_ = _ ∧ Int64.toInt _ = _ ∧ ∀ _ : Nat, _⟫; have C := Q.copy H1 ⟪_⟫ ⟪_⟫ ⟪_⟫ cp.2.2 ⟪_⟫))
  all_goals (try (have c1 : (_ : Nat) = _ := C.1; have z1 := H1.1.2.2))
  all_goals (try with_reducible exact Q.no_off H1 c1 ⟪_⟫)
  all_goals (try with_reducible have O1 := Q.off_in H1 c1 ⟪_⟫)
  all_goals (try with_reducible first | part O1 | exact of_put ⟪_⟫ O1.2.2)
  all_goals (try with_reducible have O := Q.offs H1 C ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible first | exact O.1.2.2 | exact Q.len_first O ⟪_⟫)
  -- The rest of the match length.
  all_goals (try with_reducible have JM := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ lengthRun _ _ _ _ _⟫)
  all_goals (try with_reducible part JM.2)
  all_goals (try with_reducible (have h := ⟪(255 : Int64) ≤ _ ∧ _ < Slice.len _⟫; have C := Q.len_next JM.2.1 JM.2.2 h ⟪_⟫; first | part C | (is_measure; exact measure_down JM.1 (less255 h.1))))
  all_goals (try with_reducible (have h := ⟪(255 : Int64) ≤ _ ∧ _ < Slice.len _⟫; have C := lt_in (len_pos JM.2.2) h.2; part C))
  all_goals (try with_reducible have RM := ⟪(_ ∧ lengthRun _ _ _ _ _) ∧ ¬ _⟫)
  all_goals (try with_reducible first | exact RM.1.1 | exact Sq.no_len RM.1.2 ⟪_⟫ | part (run_in (len_pos RM.1.2) ⟪_⟫))
  -- The next turn.
  all_goals (try (have N := ⟪_ = none ∧ (_ ∨ _)⟫; have D2 := N.2; have N1 := N.1; clear N; subst N1; try dsimp only at *))
  all_goals (try simp only [eq_self, and_true, true_and] at *)
  all_goals (try with_reducible exact True.intro)
  all_goals (try with_reducible (have V := Q.end_of O D2; have Z := turn_end X H.2.2.2 H.1.l K F Q H.2.1 H.2.2.1 V.1 V.2.1))
  all_goals (try with_reducible first | exact V.2.2 | exact V.2.1 | part Z | (is_measure; exact measure_down E Z.2.2))
  all_goals (try with_reducible have B := two_before Q x5 ⟪_⟫)
  all_goals (try with_reducible omega)
  all_goals (try with_reducible exact last_put Z.1 H.2.1 (by omega) ⟪_⟫)
end internal.lz4block
