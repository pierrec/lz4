import Lz4.Memory
/-! From a run on the machine to a run on Verified Garbage's, given that each step is some of its instructions. -/
namespace Lz4
variable {A Lab T I C : Type}

/-- A listing in an architecture's instructions, or `none` if a step has no translation. -/
def lines (tr : Op A → Option (List I)) (cc : CC → C) : List (Line (Op A) CC Lab) → Option (List (Line I C Lab))
  | [] => some []
  | .i x :: c => (tr x).bind fun a => (lines tr cc c).map (a.map .i ++ ·)
  | .jcc k l :: c => (lines tr cc c).map (.jcc (cc k) l :: ·)
  | .jmp l :: c => (lines tr cc c).map (.jmp l :: ·)
  | .call :: c => (lines tr cc c).map (.call :: ·)
  | .ret :: c => (lines tr cc c).map (.ret :: ·)
def linesOf (tr : Op A → Option (List I)) (cc : CC → C) (code : Lab → List (Line (Op A) CC Lab)) (l : Lab) : List (Line I C Lab) :=
  (lines tr cc (code l)).getD []

theorem lines_at {tr : Op A → Option (List I)} {cc : CC → C} {code : Lab → List (Line (Op A) CC Lab)} (all : ∀ l, (lines tr cc (code l)).isSome = true) (l : Lab) :
    lines tr cc (code l) = some (linesOf tr cc code l) := by
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.1 (all l); unfold linesOf; rw [h]; rfl

theorem link {E : Env A} {M : Cpu T I C} {tr : Op A → Option (List I)} {cc : CC → C} {R : T → St → Prop}
    (sim : ∀ {v s i j}, R v s → ok E s i → tr i = some j → ∃ v', M.execs j v = some v' ∧ R v' (next E s i))
    (cond : ∀ {v s k b}, R v s → holds s k = some b → M.cond (cc k) v = some b)
    (call : ∀ {v s}, R v s → (machine E).callOk s → M.callOk v ∧ ∀ v', M.called v v' → ∃ s', (machine E).called s s' ∧ R v' s')
    {code : Lab → List (Line (Op A) CC Lab)} (all : ∀ l, (lines tr cc (code l)).isSome = true) {Q : St → Prop} {c s}
    (r : Runs (machine E) code Q c s) : ∀ {v x}, R v s → lines tr cc c = some x → Runs M (linesOf tr cc code) (fun v' => ∃ s', Q s' ∧ R v' s') x v := by
  have at_ := lines_at all
  induction r with
  | ret q => intro v x h t; simp only [lines, Option.map_eq_some_iff] at t; obtain ⟨_, _, rfl⟩ := t; exact .ret ⟨_, q, h⟩
  | @i s s' i c e _ ih =>
    intro v x h t
    simp only [lines, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨j, h1, y, h2, rfl⟩ := t
    simp only [machine] at e; split at e
    · next o =>
      cases e; obtain ⟨v', e, h'⟩ := sim h o h1
      exact .is e (ih h' h2)
    · cases e
  | jmp _ ih => intro v x h t; simp only [lines, Option.map_eq_some_iff] at t; obtain ⟨_, _, rfl⟩ := t; exact .jmp (ih h (at_ _))
  | taken o _ ih => intro v x h t; simp only [lines, Option.map_eq_some_iff] at t; obtain ⟨_, _, rfl⟩ := t; exact .taken (cond h o) (ih h (at_ _))
  | not o _ ih => intro v x h t; simp only [lines, Option.map_eq_some_iff] at t; obtain ⟨_, h2, rfl⟩ := t; exact .not (cond h o) (ih h h2)
  | call o _ ih =>
    intro v x h t; simp only [lines, Option.map_eq_some_iff] at t; obtain ⟨_, h2, rfl⟩ := t
    exact .call (call h o).1 fun v' e => let ⟨s', e', h'⟩ := (call h o).2 v' e; ih s' e' h' h2
end Lz4
