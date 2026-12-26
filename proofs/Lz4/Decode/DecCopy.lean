import Lz4.Decode.DecMatch
/-! What the plain copies share: literals from `src`, and matches that start in `dict`. -/
namespace Lz4.Decode.Dec
variable {W : World} {M : Nat → Byte}

/-- The facts of one copy: `c` bytes to `D` in `dst`, from `a` in `src` or `dict`. -/
structure Cp (W : World) (D a c : Nat) : Prop where
  lo : W.org ≤ D
  hi : D + c ≤ W.hi
  from_ : (W.slo ≤ a ∧ a + c ≤ W.shi) ∨ (W.klo ≤ a ∧ a + c ≤ W.khi)
  apart : a + c ≤ D ∨ D + c ≤ a
  top : D + c < 281474976710656
  top' : a + c < 281474976710656

/-- `m` is `m0` with the first `k` bytes of the copy done. -/
def Cpd (m0 m : Nat → Byte) (D a k : Nat) : Prop := ∀ i, m i = if D ≤ i ∧ i < D + k then m0 (a + (i - D)) else m0 i

theorem Cpd.zero {m D a} : Cpd m m D a 0 := fun i => by rw [ite_eq_right (by omega)]

theorem and_bit (x : Nat) (j : Nat) : (2 ^ j &&& x = 0) ↔ x / 2 ^ j % 2 = 0 := by
  have t : x.testBit j = false ↔ x / 2 ^ j % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
  rw [← t]; constructor
  · intro h; have := congrArg (·.testBit j) h; simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : j = i
    · subst e; simp [h]
    · simp [e]
theorem and8 {x : Nat} : (8 &&& x = 0) ↔ x / 8 % 2 = 0 := and_bit x 3
theorem and4 {x : Nat} : (4 &&& x = 0) ↔ x / 4 % 2 = 0 := and_bit x 2
theorem and2 {x : Nat} : (2 &&& x = 0) ↔ x / 2 % 2 = 0 := and_bit x 1
theorem and1 {x : Nat} : (1 &&& x = 0) ↔ x % 2 = 0 := by simp

theorem apart_of {lo hi a c D : Nat} (h : ∀ x, a ≤ x → x < a + c → ¬ (lo ≤ x ∧ x < hi)) (h1 : lo ≤ D) (h2 : D + c ≤ hi) :
    a + c ≤ D ∨ D + c ≤ a := by
  by_cases c0 : c = 0
  · omega
  by_cases e : a ≤ lo
  · have := h lo e; omega
  · have := h a (Nat.le_refl _) (by omega); omega

set_option hygiene false in
/-- `Cpd` after some loads and stores of the copy. -/
macro "cpd" hm:term : tactic => `(tactic|
  (intro i
   dsimp only [put]
   repeat' first
     | split
     | (rw [byte_le _ _ (by omega)]; try dsimp only [put])
   all_goals first
     | (exfalso; omega)
     | (rw [$hm:term _]; split <;> first | (exfalso; omega) | rfl | (congr 1; omega))))

/-- The decoder's state after bytes were appended to its output. -/
theorem Dyn.app {out out2 : List Byte} {s t : St} (h : Dyn W M out s) {c : Nat} (hl : out2.length = out.length + c)
    (hc : s.ax + c ≤ W.hi) (cx : t.cx = s.cx) (dx : t.dx = s.dx) (bx : t.bx = s.bx) (r8 : t.r8 = s.r8) (r9 : t.r9 = s.r9)
    (ax : t.ax = s.ax + c) (h1 : ∀ i, i < out.length → out2.getD i 0 = out.getD i 0)
    (m1 : ∀ i, W.lo ≤ i → i < s.ax → t.m i = s.m i) (m2 : ∀ i, i < c → t.m (s.ax + i) = out2.getD (out.length + i) 0)
    (hk : ∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → t.m a = s.m a) : Dyn W M out2 t := by
  have a1 := h.ax
  refine ⟨cx.trans h.cx, dx.trans h.dx, r8.trans h.r8, by rw [bx]; exact h.bx, by rw [r9]; exact h.r9,
    by omega, by have := h.og; omega, by omega, fun a b => (hk a b).trans (h.keep a b), fun i hi => ?_⟩
  by_cases e : i < out.length
  · rw [m1 _ (by omega) (by omega), h1 i e]; exact h.bytes i e
  · have := m2 (i - out.length) (by omega)
    rw [show W.lo + i = s.ax + (i - out.length) by omega, this]; congr 1; omega

set_option hygiene false in
/-- A block that copies `n` bytes if bit `n` of the length is set, and goes on to `f`: `lit8` to `lit2`, and `dictShort8` to `dictShort2`. -/
macro "some_of" n:num "," e:ident "," f:ident : tactic => `(tactic|
  (have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ax := h.ax; have m := h.m
   cases arch <;> (
   uz; zs; zj h3 <;> rw [$e:ident] at h3
   · exact $f A hq (k := k) { h with } h1 (by dsimp only; omega)
   · zs; refine .jmp ($f A hq (k := k + $n) { h with ax := by dsimp only; omega, m := ?_ } (by dsimp only; omega) (by dsimp only; omega))
     cpd m)))
end Lz4.Decode.Dec
