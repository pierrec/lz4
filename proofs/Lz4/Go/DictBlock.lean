import Lz4.Go.DictInit
import Lz4.Go.DictStep
import Lz4.Go.HCBlock
/-! # `Compressor.CompressBlockWithDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true
/-- Closes a goal that is a part of the conjunction `t`. -/
macro "part " t:term : tactic => `(tactic| first
  | exact $t | exact ($t).1 | exact ($t).2 | exact ($t).1.1 | exact ($t).1.2 | exact ($t).2.1 | exact ($t).2.2 | exact ($t).1.1.1 | exact ($t).1.1.2 | exact ($t).2.1.1 | exact ($t).2.1.2
  | exact ($t).2.2.1 | exact ($t).2.2.2 | exact ($t).1.1.1.1 | exact ($t).1.1.1.2 | exact ($t).2.2.2.1 | exact ($t).2.2.2.2 | exact ($t).1.1.1.1.1 | exact ($t).1.1.1.1.2
  | exact ($t).2.2.2.2.1 | exact ($t).2.2.2.2.2 | exact ($t).1.1.1.1.1.1 | exact ($t).1.1.1.1.1.2)
section
variable {src D d : Slice UInt8} {c c' : Option Compressor} {v : Compressor} {r : Option (Option Go2Lean.Err)} {x : Int64}
theorem no_fault (h : ¬ r.getD default = none ∨ x.toInt ≤ 0) (C : ¬ r = none ∧ (r.getD default = none ↔ (some (none : Option Go2Lean.Err)).getD default = none ∧ ¬ False)) (p : 0 < x.toInt) : False :=
  h.elim (fun h => h (calm C)) (fun h => absurd p (Int.not_lt.2 h))
theorem ready_in (h : indexed c) : ready c := h.1
theorem len_ok {n : Int} (P : n + src.data.size < 281474976710624 ∧ indexed c) (n0 : 0 ≤ n) : 0 ≤ src.len.toInt ∧ src.len.toInt < 281474976710656 := by rw [len64]; omega
end
/-- Fails if the goal is not that the measure of a loop gets smaller. On other goals, Lean takes minutes to see that `measure_down` does not fit. -/
elab "is_measure" : tactic => do
  unless (← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)).cleanupAnnotations.getAppFn.isConstOf ``Std.WP.Variant.EvalsBelow do throwError "no measure"
theorem Compressor.compressBlockDict.correct : Compressor.compressBlockDict.spec := by
  intro c src dst
  vcgen +jp [Compressor.compressBlockDict, -Slice.set_spec, Slice.set_panics, -Slice.within_spec, Slice.within_panics]
  all_goals (try with_reducible exact same_refl _)
  all_goals (try with_reducible exact some_ne)
  all_goals clear_lets
  all_goals go_zeta
  all_goals (try with_reducible assumption)
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_prop_eq_and, eq_self, Bool.false_eq_true, false_implies, true_implies, and_true, cast_nat] at *)
  all_goals have P := ⟪_ ∧ indexed c⟫
  -- Before the loop, and what a panic returns.
  all_goals (try with_reducible first
    | exact ready_in P.2 | exact (len_ok P (Int.natCast_nonneg _)).1 | exact (len_ok P (Int.natCast_nonneg _)).2
    | exact zero64 | exact Int.le_refl 0 | exact Int.le_of_eq zero64.symm | exact DictGo.Added.zero)
  all_goals (try have B := ⟪(ready r ∧ cleared r) ∧ keepsDict r c⟫)
  all_goals (try with_reducible exact ready_ne B.1.1)
  all_goals (try (cases ⟪r = some _⟫; with_reducible first | exact B.1.1 | exact B.2))
  all_goals (try have E := env P ⟪_⟫ ⟪_⟫)
  all_goals (try (have V := ⟪((_ ∧ ready c_1) ∧ keepsDict c_1 c) ∧ _ ∧ ¬ _⟫; have K := V.1.2; have R1 := V.1.1.2; have z := V.1.1.1.1; have O := V.2.1))
  all_goals (try (have V := ⟪_ ∧ ((_ ∧ ready c_1) ∧ keepsDict c_1 c) ∧ _⟫; have K := V.2.1.2; have R1 := V.2.1.1.2; have z := V.2.1.1.1.1; have O := V.2.2))
  all_goals (try have l := E.at ⟪_ < src.len - 14⟫)
  all_goals (try with_reducible exact O.2)
  all_goals (try with_reducible exact ref_pos ⟪_⟫)
  all_goals (try have A := added_at O.2)
  all_goals (try (have K1 := ⟪ready r_1 ∧ keepsDict r_1 c_1⟫; have KR := keeps_dict K1.2 K; have RR := K1.1))
  all_goals (try with_reducible first | exact z | exact R1 | exact K | exact RR | exact KR | exact P.2.1)
  all_goals (try (have L := E.L; have S := E.S; have z' := E.z; have D1 := E.D1; have a0 := A.2.2.1))
  all_goals (try with_reducible omega)
  -- The two loops that find where a match in `src` starts, and what is before and after them.
  all_goals (try (have C := cand_src E ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ a0 O.1.1.2; with_reducible part C))
  all_goals (try (have C := cand_dict E KR ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ a0 O.1.1.2; with_reducible part C))
  all_goals (try (have J := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ InS src _ anchor _ _ _ _⟫; have I := J.2.2))
  all_goals (try (have I := (⟪_ ∧ InS src _ anchor _ _ _ _ ∧ ¬ _⟫).2.1))
  all_goals (try (have J := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ InD src _ anchor _ _ _ _⟫; have I := J.2.2))
  all_goals (try (have I := (⟪_ ∧ InD src _ anchor _ _ _ _ ∧ ¬ _⟫).2.1))
  all_goals (try (have J := ⟪Std.WP.Variant.EvalsTo _ _ _ ∧ _ ∧ InF src _ _ _ _ _⟫; have F := J.2.2))
  all_goals (try (have F := (⟪_ ∧ InF src _ _ _ _ _ ∧ ¬ _⟫).2.1))
  all_goals (try (with_reducible part I))
  all_goals (try (with_reducible part F))
  all_goals (try (with_reducible exact stop_at ⟪_⟫ ⟪_⟫))
  all_goals (try (have C := (call_src E I).1; with_reducible part C))
  all_goals (try (have C := get_at E I a0 ⟪_⟫; with_reducible part C))
  all_goals (try (have C := back_src E I a0 ⟪_⟫ ⟪_⟫; with_reducible first | part C.1 | (is_measure; exact measure_down J.1 C.2)))
  all_goals (try (with_reducible exact indexed_of P RR KR))
  all_goals (try (have C := start_fwd I; with_reducible part C))
  all_goals (try (have C := get_dict E I a0 ⟪_⟫; with_reducible part C))
  all_goals (try (have C := back_dict E I a0 ⟪_⟫ ⟪_⟫; with_reducible first | part C.1 | (is_measure; exact measure_down J.1 C.2)))
  all_goals (try (have C := call_wrap E I a0 F; with_reducible part C))
  all_goals (try (have C := get_fwd E I a0 F ⟪_⟫; with_reducible part C))
  all_goals (try (have C := step_fwd E I a0 F ⟪_⟫ ⟪_⟫; with_reducible first | part C.1 | (is_measure; exact measure_down J.1 C.2)))
  -- A match, or none here.
  all_goals (try first
    | (have F := chosen E a0 ⟪_⟫; have N := F.nums E a0; have X := F.next E O; have M := F.le; have M1 := F.n4; have M2 := F.s; have M3 := F.fits)
    | (have C := skip E O ⟪_⟫; with_reducible first | part C.1 | (is_measure; exact measure_down V.1 C.2)))
  all_goals (try have Y := ⟪Part _ src anchor _⟫)
  all_goals (try (with_reducible part N))
  all_goals (try (with_reducible (is_measure; exact measure_down V.1 X.2.2.2)))
  all_goals (try (with_reducible exact next_seq E O.2 F Y (⟪_ ∧ sequenced _ _ _ _ _ _ _⟫).2))
  all_goals (try (with_reducible exact (⟪ready r_4 ∧ _⟫).1))
  all_goals (try (with_reducible exact keeps_dict (⟪ready r_4 ∧ _⟫).2 KR))
  all_goals (try exact short_same (short_seq E O.2 F Y ⟪_⟫) z lost_size)
  -- The end, and after a panic.
  all_goals (try with_reducible first | exact lost_size | exact keeps_lost)
  all_goals (try exact ready_lost P.2.1)
  all_goals (try exact absurd (⟪_ ∧ (0 : Int) < Int64.toInt 0⟫).2 (by decide))
  all_goals (try (have T := tail_at E O.2 z ⟪_⟫ ⟪_⟫))
  all_goals (try (have T := tail_at E O.2 z (⟪_ ∧ _⟫).1 ⟪_⟫))
  all_goals (try (have G := E.rest O.2; have G1 := E.di1 O.2 z))
  all_goals (try exact absurd (calm ⟪_⟫) ⟪_⟫)
  all_goals (try exact short_cap' ⟪_⟫ ⟪_⟫ (by omega))
  all_goals (try exact short_same (short_token O.2 ⟪_⟫) z lost_size)
  all_goals (try exact short_same (short_ext E O.2 z (⟪_ ∧ _⟫).1 ⟪_⟫) z lost_size)
  all_goals (try exact short_same (short_tail E O.2 z (⟪_ ∧ _⟫).1 ⟪_ ∧ extended _ _ _ _ _⟫ ⟪_⟫) z lost_size)
  all_goals (try (have BD := block_done E O.2 z ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟨⟪_⟫, ⟪_⟫, ⟪_⟫⟩))
  all_goals (try (rw [dict_of E K]; exact BD.1))
  all_goals (try exact (no_fault ⟪_⟫ ⟪_⟫ BD.2.1).elim)
  all_goals (try omega)
  · exact (start_added (dst := dst) (D := dst)).1.2
  · exact start_added.2
go_spec Compressor.compressBlockDict.correct
end internal.lz4block
