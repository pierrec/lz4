/-! **Trusted**: how a listing runs, on any machine. Verified Garbage says what an instruction does and when a condition holds, but
its programs have no jumps between labels, so the rules for those are here. -/
namespace Lz4

/-- A line of a listing, whose instructions are `I`, conditions `C` and labels `L`. -/
inductive Line (I C L : Type) | i (x : I) | jcc (c : C) (l : L) | jmp (l : L) | call | ret

/-- What an amd64 CPU may have: Go's `hasAVX2` and `hasPrefetchW`. -/
inductive Feat | avx2 | pfw

/-- A machine with states `S`. `none` is a fault, or a condition on a flag that is undefined. -/
structure Cpu (S I C : Type) where
  exec : I → S → Option S
  cond : C → S → Option Bool
  /-- What a call needs, and the states that it may return in. A machine that does not say what a call does has none. -/
  callOk : S → Prop := fun _ => False
  called : S → S → Prop := fun _ _ => False

/-- A finite run to `RET`, without a fault, to a state in `Q`. After a call it goes on from every state that `called` allows. -/
inductive Runs {S I C L : Type} (M : Cpu S I C) (code : L → List (Line I C L)) (Q : S → Prop) : List (Line I C L) → S → Prop
  | ret {s c} : Q s → Runs M code Q (.ret :: c) s
  | i {s s' x c} : M.exec x s = some s' → Runs M code Q c s' → Runs M code Q (.i x :: c) s
  | jmp {s l c} : Runs M code Q (code l) s → Runs M code Q (.jmp l :: c) s
  | taken {s k l c} : M.cond k s = some true → Runs M code Q (code l) s → Runs M code Q (.jcc k l :: c) s
  | not {s k l c} : M.cond k s = some false → Runs M code Q c s → Runs M code Q (.jcc k l :: c) s
  | call {s c} : M.callOk s → (∀ t, M.called s t → Runs M code Q c t) → Runs M code Q (.call :: c) s
end Lz4
