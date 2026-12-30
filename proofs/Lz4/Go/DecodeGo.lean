import Lz4.Go.DecodeGoFacts
/-! # The Go decoder that systems with no assembly use -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block.DecSteps
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

/-- Drops the values that nothing uses, the last ones first as they use those before them. -/
elab "clear_old" : tactic => do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  for d in (← g.getDecl).lctx.foldl (fun l d => if d.isLet then d :: l else l) [] do g ← g.tryClear d.fvarId
  Lean.Elab.Tactic.replaceMainGoal [g]
/-- Puts the values of numbers and slices in place of their names, and writes all casts to `Int` in one way. -/
elab "inline_lets" : tactic => do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  repeat
    let some d := (← g.getDecl).lctx.findDecl? fun d => if d.isLet && !d.isImplementationDetail && (d.type.isConst || d.type.isApp) then some d else none | break
    let (fs, h) ← g.revert #[d.fvarId] true
    let .letE _ _ v b _ := (← h.getType).consumeMData | break
    let h ← h.replaceTargetDefEq (b.instantiate1 v)
    g := (← h.introNP (fs.size - 1)).2
  let cast (e : Lean.Expr) := e.replace fun
    | .app (.app (.app (.const ``NatCast.natCast [_]) t) i) n => some (.app (.app (.app (.const ``Nat.cast [.zero]) t) i) n)
    | _ => none
  for d in (← g.getDecl).lctx do
    unless d.isLet || d.isImplementationDetail do
      let t := cast (← Lean.instantiateMVars d.type)
      if t != d.type then g ← g.replaceLocalDeclDefEq d.fvarId t
  g ← g.replaceTargetDefEq (cast (← Lean.instantiateMVars (← g.getType)))
  Lean.Elab.Tactic.replaceMainGoal [g]
/-- Drops what is said of the ways through an `if`. -/
elab "clear_ex" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let mut fs := #[]
  for d in (← g.getDecl).lctx do
    unless d.isLet || d.isImplementationDetail do
      let t := d.type.consumeMData
      if t.isAppOf ``Or || t.isAppOf ``Lean.Order.meet || t.isLet || t.isAppOfArity ``And 2 && t.appArg!.consumeMData.isAppOf ``Or then fs := fs.push d.fvarId
  Lean.Elab.Tactic.replaceMainGoal [← g.tryClearMany fs]
theorem _root_.internal.lz4block.decodeBlockGo_func1.correct : decodeBlockGo_func1.spec := by
  intro panicking ret
  go_verify [decodeBlockGo_func1]
go_spec decodeBlockGo_func1.correct

theorem word_two {p : Slice UInt8} {y : UInt16} (h : 2 ≤ p.data.size) (e : y.toNat = Binary.valueOf false (p.data.toList.take 2)) : isWord p (conv y) := by
  have c : (conv y : UInt64).toNat = y.toNat := by
    have := y.toNat_lt
    show (UInt64.ofInt (y.toNat : Int)).toNat = _
    rw [UInt64.ofInt, UInt64.toNat_ofNat']; omega
  show (conv y : UInt64).toNat = _
  obtain ⟨⟨l⟩, z⟩ := p
  rw [c, e]
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h
  · simp at h
  · simp [Binary.valueOf, Binary.leValue, Binary.beValue]; omega
theorem _root_.internal.lz4block.u16.correct : u16.spec := by
  intro p
  by_cases h : p.size < 2
  · rw [u16, Std.binaryLittleUint16_short p h]
    vcgen
    exact Int.ofNat_lt.2 h
  · have h := Nat.le_of_not_lt h
    vcgen [u16]
    · exact h
    · exact Int.ofNat_le.2 h
    · exact word_two h ⟪_ = Binary.valueOf false _⟫
go_spec u16.correct

theorem _root_.internal.lz4block.decodeBlockGo.correct : decodeBlockGo.spec := by
  intro dst src dict
  vcgen +jp [decodeBlockGo, Go2Lean.Slice.get_panics, Go2Lean.Slice.slice_panics, Go2Lean.Slice.extract_panics, Go2Lean.Slice.within_panics]
  all_goals clear_old
  all_goals have sp := ⟪(_ : Int) + _ + _ < 281474976710624⟫
  all_goals (try with_reducible exact some_ne)
  all_goals (try with_reducible exact absurd ⟪some _ = none⟫ some_ne)
  -- Before the loop.
  case vc1 => exact bad_ok (bad_empty ⟪src.len = 0⟫) rfl rfl
  case vc2 => exact seq_first ⟪¬ src.len = 0⟫
  -- After it.
  case vc4 => have H := ⟪_ ∧ (¬ true = true → _) ∧ _⟫; exact returns H ⟪_ = some _⟫ ⟪(false = true → _) ∧ _⟫
  case vc6 => exact ends sp ⟪_ ∧ (¬ true = true → _) ∧ _⟫ ⟪_ = none⟫ ⟪(false = true → _) ∧ _⟫
  -- When it panics.
  all_goals (try refine panicked ⟪(true = true → _) ∧ _⟫ fun nb => ?_)
  all_goals inline_lets
  -- Each of these is a lemma of its own: Lean takes too long to put them together as one proof.
  all_goals (as_aux_lemma =>
    -- In a turn.
    all_goals have T := turn_is ⟪Lean.Order.meet (Variant.EvalsTo _ ((_ : Slice UInt8), (_ : Ret), (_ : UInt64), (_ : UInt64)) _) _⟫
    all_goals obtain ⟨E0, ⟨⟨z, A⟩, _⟩, rn⟩ := T
    all_goals subst rn
    all_goals (try with_reducible exact True.intro)
    all_goals (try with_reducible first | exact z | exact A | exact seq_end ⟪¬ _ < conv src.len⟫)
    all_goals have hsi := ⟪_ < conv src.len⟫
    -- The number of literals, or the length of a match.
    all_goals (try with_reducible exact no_ret ⟪_ = true⟫ ⟪_ = none⟫)
    all_goals (try (have H := ⟪_ ∧ (¬ true = true → _) ∧ _⟫; exact H.2.2))
    all_goals (try exact (token A sp hsi rfl).1 (by assumption))
    all_goals (try with_reducible exact rfl)
    all_goals (try (have T := turn_is ⟪Lean.Order.meet (Variant.EvalsTo _ ((_ : Ret), (_ : UInt64), (_ : UInt64)) _) _⟫; obtain ⟨E1, ⟨L1, _⟩, rn1⟩ := T))
    all_goals (try have L1 := L1 (by decide))
    all_goals (try subst rn1)
    all_goals (try with_reducible exact True.intro)
    all_goals (try have g := ⟪0 ≤ (conv _ : Int64).toInt ∧ (conv _ : Int64).toInt < _⟫)
    all_goals (try have N := lits_next L1 sp g)
    all_goals (try have N := len_next L1 sp g)
    all_goals (try exact absurd ⟪(conv _ : Int64) < 0⟫ N.1)
    all_goals (try (have q := ⟪¬ (_ : UInt64) = 255⟫; first | exact (N.2.2.2 q).1 | exact (N.2.2.2 q).2 | exact N.2.2.2 q))
    all_goals (try (have q := Classical.not_not.1 ⟪¬ ¬ (_ : UInt64) = 255⟫; first | (is_measure; exact measure_down E1 N.2.1) | exact N.2.2.1 q))
    all_goals (try exact nb (lits_bad L1 z sp ⟪_⟫))
    -- The literals.
    all_goals (try with_reducible assumption)
    all_goals (try have z0 := zero64)
    all_goals (try (have T := lits_two A sp hsi rfl (by assumption) (by assumption); obtain ⟨rn2, L2, l2⟩ := T))
    all_goals (try have k : _ ∧ _ := lits_in16 L2 z sp l2 ⟪_⟫ nb)
    all_goals (try have k : _ ∧ _ := lits_all L2 z sp l2 nb)
    all_goals (try (have T := lits_join A rfl z sp hsi rfl (by assumption); obtain ⟨rn3, z3, M, dm⟩ := T))
    all_goals (try subst rn3)
    all_goals (try with_reducible exact True.intro)
    all_goals (try (have q := ⟪conv src.len ≤ _⟫; first | exact z3 | exact (mid_end M q).1 | exact (mid_end M q).2))
    -- The offset.
    all_goals (try have hs := ⟪¬ conv src.len ≤ _⟫)
    all_goals (try have ps := ⟪Part _ src (conv _) src.len⟫)
    all_goals (try have k2 := mid_in sp hs)
    all_goals (try have k3 := mid_two M z3 sp hs ps nb)
    all_goals (try have qw := ⟪(2 : Int) ≤ _ ∧ isWord _ _⟫)
    all_goals (try have O := mid_off M z3 sp hs ps qw)
    all_goals (try exact bad_ok (O.1 ⟪(_ : UInt64) = 0⟫) (Int.ofNat_inj.1 z3) rfl)
    all_goals (try have o := ⟪¬ (_ : UInt64) = 0⟫)
    all_goals (try with_reducible exact o)
    all_goals (try with_reducible exact O.2.2.1 o ⟪_⟫)
    -- A match that is short and starts far enough back.
    all_goals (try (have h16 := ⟪(_ : UInt64) ≤ 16⟫; have L3 := O.2.1 o (g' h16); have hn := ⟪(_ ∧ _) ∧ _ + 16 ≤ (conv _ : UInt64)⟫; have k4 := near_in L3 z3 sp hn; have k5 := len_nat L3 z3 sp))
    all_goals (try have NP := near_put L3 z3 sp hn h16 ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible first | exact NP.1 | exact NP.2 | (is_measure; have l := next_less z A NP.1 NP.2 (by omega); exact measure_down E0 l))
    -- The length.
    all_goals (try exact nb (len_bad L1 z3 sp ⟪_⟫))
    all_goals (try (have T := len_join M rfl z3 sp hs ps qw o ⟪_⟫; obtain ⟨rn5, z5, L5, dm5⟩ := T))
    all_goals (try subst rn5)
    all_goals (try with_reducible exact True.intro)
    all_goals (try have k6 := len_nat L5 z5 sp)
    -- What the dictionary has of it.
    all_goals (try have k7 := dict_ok L5 z5 sp ⟪_⟫ nb)
    all_goals (try (have q := ⟪(0 : Int) ≤ _ ∧ _ ∧ dict.len.toInt ≤ _⟫; have DP := dict_put L5 z5 sp ⟪_⟫ ⟪_⟫ q.1 ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; have m0 := ⟪(_ - _ : UInt64) = 0⟫; have k8 := dict_less L5 z5 sp m0))
    all_goals (try with_reducible first | exact DP.1 | exact DP.2.1 m0 | (is_measure; have l := next_less z A DP.1 (DP.2.1 m0) (by omega); exact measure_down E0 l))
    all_goals (try (have T := dict_join L5 z5 sp ⟪_⟫; obtain ⟨R, z6, dz, sum⟩ := T))
    all_goals (try have k9 := rep_in R z6 dz sp)
    -- The loop that doubles.
    all_goals (try with_reducible first | exact z6 | exact R | exact doubled_first R)
    all_goals (try (have T := meet_and ⟪Lean.Order.meet (Variant.EvalsTo _ ((_ : Slice UInt8), (_ : UInt64)) _) _⟫; obtain ⟨E7, ⟨⟨z7, R7⟩, D7⟩, _⟩ := T))
    all_goals (try with_reducible first | exact z7 | exact R7 | exact D7)
    all_goals (try have k10 := rep_in R7 z7 dz sp)
    all_goals (try have k11 := rep_ok R7 z7 dz sp ⟪_⟫ ⟪_⟫ nb)
    all_goals (try with_reducible exact copy_size ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible exact put_size ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible exact tail_size ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible exact tail_in ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible exact Int.le_of_eq (len64 _))
    all_goals (try have DN := double_next ⟪_⟫ D7 R7 z7 dz sp zero64 ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible first | exact DN.1 | exact DN.2.1 | exact DN.2.2.1 | (is_measure; exact measure_down E7 DN.2.2.2))
    -- The last copy.
    all_goals (try (have T := last_join R z6 dz sp ⟪_⟫; obtain ⟨X, sum8⟩ := T))
    all_goals (try have k12 := last_from X)
    all_goals (try have k11 := last_room X nb)
    all_goals (try have k13 := last_ok X ⟪_⟫ nb)
    all_goals (try have LP := last_put X sp ⟪_⟫ zero64 ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible first | exact LP.1 | exact LP.2.1 | (is_measure; have l := next_less z A LP.1 LP.2.1 (by omega); exact measure_down E0 l))
    -- All that is left is where a slice starts and ends.
    all_goals (try with_reducible exact len_less ⟪_⟫)
    all_goals clear_ex
    all_goals (try omega)
    all_goals (try with_reducible exact rfl)
    all_goals exact ⟪¬ (_ ∧ _)⟫ ⟨(seq_in sp hsi).1, (seq_in sp hsi).2.1⟩)
end internal.lz4block.DecSteps
