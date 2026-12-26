import Lz4.Decode.Tac
namespace Lz4.Decode
variable {arch : Arch}
variable {W : World} {D off n : Nat} {M : Nat → Byte} {Q : St → Prop}

/-- What holds throughout a wild copy that ends at `T`, up to 32 bytes past which it may write. -/
structure Wild (W : World) (D off n : Nat) (s : St) (T : Nat) : Prop where
  cx : Cx W D off n
  r13 : s.r13 = T
  r10 : s.r10 = off
  tail : s.tail = 0 ∧ T = D + n ∨ s.tail = 32 ∧ T + 32 = D + n ∧ D + 64 ≤ T
  room : T + 32 ≤ W.hi

/-- `next` accepts a state with the whole match copied. -/
def Lands (D off n : Nat) (M : Nat → Byte) (Q : St → Prop) : Prop :=
  ∀ s : St, s.ax = D + n → Agree M D off s.m (D + n) → Q s

theorem tailCopy (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hk : Mul off s.r10) (h : 32 ≤ s.r10)
    (hD : D ≤ s.ax) (h1 : s.ax + 32 = D + n) (h2 : D + s.r10 ≤ s.ax + off) (hA : Agree M D off s.m s.ax) :
    Copies arch W Q .L_tailCopy s := by
  have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zs
  refine .jmp (.ret (hq _ ?_ ?_)) <;> dsimp only
  · omega
  · bytes hk)

theorem tailMultiple (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hk : Mul off s.r10) (h0 : 0 < s.r10)
    (hD : D + 64 ≤ s.ax) (h1 : s.ax + 32 = D + n) (h2 : D + s.r10 ≤ s.ax + off) (hA : Agree M D off s.m s.ax) :
    Copies arch W Q .L_tailMultiple s := by
  generalize hj : 32 - s.r10 = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zs; zj h
  · exact tailCopy hq _ cx hk (by (try dsimp only); omega) (by (try dsimp only); omega) h1 h2 hA
  · zs
    exact .jmp (ih _ (by (try dsimp only); omega) _ (hk.add hk) (by (try dsimp only); omega) hD h1
      (by (try dsimp only); omega) hA rfl))

theorem wildDone (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hA : Agree M D off s.m T) :
    Copies arch W Q .L_wildDone s := by
  cases arch <;> (
  open_w; zs; zj h
  · exact .ret (hq _ (by (try dsimp only); omega) (by (try dsimp only); intro i hi; exact hA i (by omega)))
  · exact .jmp (tailMultiple hq _ cx (Mul.one.of_eq e10) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega)
      (by (try dsimp only); omega) (by (try dsimp only); rw [e13]; exact hA)))

theorem farLoop (hq : Lands D off n M Q) (s : St) (T k : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (h1 : s.ax ≤ T) (hk : Mul off k) (h2 : 32 ≤ k) (h3 : s.r11 + k = s.ax)
    (h4 : D ≤ s.r11 + off) : Copies arch W Q .L_farLoop s := by
  generalize hj : T - s.ax = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · refine ih _ ?_ _ w' ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> try omega
    bytes hk
  · refine .jmp (wildDone hq _ T w' ?_)
    try dsimp only
    bytes hk)

theorem farLoop64 (hq : Lands D off n M Q) (s : St) (T k : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hk : Mul off k) (h2 : 64 ≤ k) (h3 : s.r11 + k = s.ax)
    (h4 : D ≤ s.r11 + off) (h5 : s.ax + s.r12 = T) (h6 : 64 ≤ s.r12) : Copies arch W Q .L_farLoop64 s := by
  generalize hj : T - s.ax = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · refine ih _ ?_ _ w' ?_ ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> try omega
    bytes hk
  · (first | refine .jmp (.jmp ?_) | refine .jmp ?_) <;> refine farLoop hq _ T k w' ?_ ?_ ?_ hk ?_ ?_ ?_ <;> (try dsimp only) <;> try omega
    bytes hk)

theorem farLoopAVX2 (hq : Lands D off n M Q) (s : St) (T k : Nat) (w : Wild W D off n s T) (hD : D ≤ s.di)
    (hA : Agree M D off s.m s.di) (hk : Mul off k) (h2 : 64 ≤ k) (h3 : s.r11 + k = s.di)
    (h4 : D ≤ s.r11 + off) (h5 : s.di + s.r12 = T) (h6 : 64 ≤ s.r12) : Copies .amd64 W Q .L_farLoopAVX2 s := by
  generalize hj : T - s.di = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  open_w; zs; zj h
  · refine ih _ ?_ _ w' ?_ ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> try omega
    bytes hk
  · zs
    (first | refine .jmp (.jmp ?_) | refine .jmp ?_) <;> refine farLoop hq _ T k w' ?_ ?_ ?_ hk ?_ ?_ ?_ <;> (try dsimp only) <;> try omega
    bytes hk

theorem farLoopPrefetchW (hq : Lands D off n M Q) (s : St) (T k : Nat) (w : Wild W D off n s T) (hD : D ≤ s.di)
    (hA : Agree M D off s.m s.di) (hk : Mul off k) (h2 : 64 ≤ k) (h3 : s.r11 + k = s.di)
    (h4 : D ≤ s.r11 + off) (h5 : s.di + s.r12 = T) (h6 : 64 ≤ s.r12) : Copies .amd64 W Q .L_farLoopPrefetchW s := by
  generalize hj : T - s.di = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  open_w; zs; zj h
  · refine ih _ ?_ _ w' ?_ ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> try omega
    bytes hk
  · zs
    (first | refine .jmp (.jmp ?_) | refine .jmp ?_) <;> refine farLoop hq _ T k w' ?_ ?_ ?_ hk ?_ ?_ ?_ <;> (try dsimp only) <;> try omega
    bytes hk

theorem farSetup64 (hq : Lands D off n M Q) (s : St) (T k : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hk : Mul off k) (h2 : 64 ≤ k) (h3 : s.r11 + k = s.ax)
    (h4 : D ≤ s.r11 + off) (h5 : s.ax + 64 ≤ T) : Copies arch W Q .L_farSetup64 s := by
  cases arch
  · open_w; zs; zj h
    · uz; zs; zj h
      · refine farLoopAVX2 hq _ T k w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> first | omega | exact hA
      · zs; zj h
        · refine farLoopPrefetchW hq _ T k w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> first | omega | exact hA
        · refine .jmp (farLoopAVX2 hq _ T k w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> first | omega | exact hA
    · zs
      refine .jmp (farLoop64 hq _ T k w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> first | omega | exact hA
  · open_w; zs
    refine .jmp (farLoop64 hq _ T k w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> first | omega | exact hA

theorem farMultiple (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hk : Mul off s.r12) (h0 : 0 < s.r12) (hd : Mul off s.di) (h1 : s.di < 512)
    (h2 : D + 512 + s.r12 ≤ s.ax + off) (h3 : D ≤ s.ax) (h5 : s.ax + 64 ≤ T) (h6 : W.lo + 512 + s.r12 ≤ s.ax) :
    Copies arch W Q .L_farMultiple s := by
  generalize hj : 512 - s.di = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  have hd' : Mul off (s.di + s.r12) := hd.add hk
  cases arch <;> (
  open_w; zs; zj h
  · refine ih _ ?_ _ w' ?_ ?_ ?_ ?_ hd' ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> first | omega | assumption
  · zs
    refine .jmp (farSetup64 hq _ T _ w' ?_ ?_ hd' ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> first | omega | exact hA)

theorem farStart (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hk : Mul off s.di) (h2 : 32 ≤ s.di) (h3 : s.r11 + s.di = s.ax)
    (h4 : D ≤ s.r11 + off) (h8 : s.di < 512) (h5 : lapEnd arch s + 64 ≤ T) (h6 : D + 512 + s.di ≤ lapEnd arch s + off)
    (h7 : W.lo + 512 + s.di ≤ lapEnd arch s) (q : Nat) (hj : s.ax + 32 * (q + 1) = lapEnd arch s) :
    Copies arch W Q .L_farStart s := by
  cases arch <;> dsimp only [lapEnd] at * <;> (
  induction q generalizing s with
  | zero =>
    open_w; zs; zj h
    · omega
    · zs
      refine .jmp (farMultiple hq _ T w' ?_ ?_ hk ?_ hk ?_ ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> try omega
      bytes hk
  | succ q ih =>
    open_w; zs; zj h
    · refine ih _ w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> try omega
      bytes hk
    · omega)

theorem farLong (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hk : Mul off s.di) (h2 : 64 ≤ s.di) (h3 : s.r11 + s.di = s.ax)
    (h4 : D ≤ s.r11 + off) (h5 : s.ax + s.r12 = T) : Copies arch W Q .L_farLong s := by
  cases arch <;> (
  open_w; zs; zj h
  · refine farLoop hq _ T _ w' ?_ ?_ ?_ hk ?_ ?_ ?_ <;> (try dsimp only) <;> first | omega | exact hA
  · zs; zj h'
    · refine farSetup64 hq _ T _ w' ?_ ?_ hk ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> first | omega | exact hA
    · zs
      refine .jmp (farStart hq _ T w' ?_ ?_ hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ 15 ?_) <;> (try dsimp only [lapEnd]) <;> first | omega | exact hA)
end Lz4.Decode
