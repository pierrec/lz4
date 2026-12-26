import Lz4.Decode.DecMatch
/-! What the plain copies share: literals from `src`, and matches that start in `dict`. -/
namespace Lz4.Decode.Dec
variable {arch : Arch} {W : World} {M : Nat → Byte} {Q : St → Prop} {s0 : St} {D a c : Nat} {d : Bool}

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

/-! ### The copies
The blocks that copy literals from `src` and those that copy from `dict` differ in the registers, and in what comes next. -/
/-- `k` bytes of the copy done, from `dict` if `d`, and what comes next needs of the registers. -/
structure Ci (d : Bool) (s0 : St) (D a k : Nat) (t : St) : Prop where
  cx : t.cx = s0.cx
  dx : t.dx = s0.dx
  bx : t.bx = s0.bx
  r8 : t.r8 = s0.r8
  r9 : t.r9 = s0.r9
  o : cond d (t.si = s0.si ∧ t.r10 = s0.r10) (t.di = s0.di)
  ax : t.ax = D + k
  m : Cpd s0.m t.m D a k
/-- What comes next is right. -/
abbrev Cq (arch : Arch) (W : World) (Q : St → Prop) (d : Bool) (s0 : St) (D a c : Nat) : Prop :=
  ∀ t : St, Ci d s0 D a c t → (d = false → t.si = a + c) → At arch W Q (cond d .L_dictDone .L_match) t

/-- From here on only this much is known of the memory. -/
theorem Cpd.cut {code : Lab → List Ln} {E : Env Arg} {C} {s : St} {m0 : Nat → Byte} (k : Nat) (hm : Cpd m0 s.m D a k)
    (h : ∀ m, Cpd m0 m D a k → Runs (machine E) code Q C { s with m := m }) : Runs (machine E) code Q C s := h s.m hm

theorem copy0 (_ : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.si = a + k)
    (h2 : k + s.r14 % 1 = c) : At arch W Q (cond d .L_dictShort0 .L_lit0) s := by
  obtain rfl : k = c := by omega
  cases d <;> cases arch <;> dsimp only [cond] at h1 ⊢ <;> (
  uz; exact .jmp (hq _ h fun e => by cases e <;> exact h1))

set_option hygiene false in
/-- A block that copies `n` bytes if bit `n` of the length is set, and goes on to `f`. -/
macro "some_of" n:num "," e:ident "," f:ident : tactic => `(tactic|
  (have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ax := h.ax; have m := h.m
   cases d <;> cases arch <;> dsimp only [cond] at h1 ⊢ <;> (
   uz; zs; zj h3 <;> rw [$e:ident] at h3
   · exact $f A hq (k := k) { h with } h1 (by dsimp only; omega)
   · zs; refine .jmp ($f A hq (k := k + $n) { h with ax := by dsimp only; omega, m := ?_ } (by dsimp only [cond]; omega) (by dsimp only; omega))
     cpd m)))
theorem copy1 (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.si = a + k)
    (h2 : k + s.r14 % 2 = c) : At arch W Q (cond d .L_dictShort1 .L_lit1) s := by some_of 1, and1, copy0
theorem copy2 (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.si = a + k)
    (h2 : k + s.r14 % 4 = c) : At arch W Q (cond d .L_dictShort2 .L_lit2) s := by some_of 2, and2, copy1
theorem copy4 (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.si = a + k)
    (h2 : k + s.r14 % 8 = c) : At arch W Q (cond d .L_dictShort4 .L_lit4) s := by some_of 4, and4, copy2
theorem copy8 (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.si = a + k)
    (h2 : k + s.r14 = c) (h4 : s.r14 < 16) : At arch W Q (cond d .L_dictShort8 .L_lit8) s := by some_of 8, and8, copy4

theorem copy16 (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.si = a + k)
    (h2 : k + s.r14 = c) : At arch W Q (cond d .L_dictShort .L_lit) s := by
  generalize hj : s.r14 = j at h2
  induction j using Nat.strongRecOn generalizing s k with
  | _ j ih =>
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ax := h.ax; have m := h.m
  cases d <;> cases arch <;> dsimp only [cond] at h1 ⊢ <;> (
  uz; zs; zj h3
  · exact copy8 A hq (k := k) { h with } h1 (by dsimp only; omega) h3
  · zs; refine .jmp (ih (j - 16) (by omega) (k := k + 16) { h with ax := by dsimp only; omega, m := ?_ }
      (by dsimp only [cond]; omega) (by dsimp only; omega) (by omega))
    cpd m)

theorem copyLoop (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} {k} (h : Ci d s0 D a k s) (h1 : cond d s.r11 s.r10 = a + k)
    (h2 : s.r12 + 32 = D + c) (h3 : cond d s.di s.r11 + 32 = a + c) (h4 : k + 32 ≤ c) (h6 : d = false → s.si = a + c) :
    At arch W Q (cond d .L_dictLoop .L_litLoop) s := by
  generalize hj : c - k = j
  induction j using Nat.strongRecOn generalizing s k with
  | _ j ih =>
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ax := h.ax; have m := h.m
  cases d <;> cases arch <;> dsimp only [cond] at h1 h3 ⊢ <;> (
  uz; zm
  refine Cpd.cut (m0 := s0.m) (D := D) (a := a) (k + 32) (by cpd m) fun m' m2 => ?_
  dsimp only; zs; zj h5
  · exact ih (c - (k + 32)) (by omega) (k := k + 32) { h with ax := by dsimp only; omega, m := m2 }
      (by dsimp only [cond]; omega) h2 h3 (by omega) h6 rfl
  · zs; refine .jmp (hq _ { h with ax := by dsimp only; omega, m := ?_ } h6)
    cpd m2)

theorem copyCall (A : Cp W D a c) (hq : Cq arch W Q d s0 D a c) {s : St} (h : Ci d s0 D a 0 s) (h1 : cond d s.r11 s.si = a)
    (h2 : s.r14 = c) : At arch W Q (cond d .L_dictCall .L_litCall) s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, o, ax, m⟩ := h
  cases d <;> cases arch <;> dsimp only [cond] at h1 o ⊢ <;> (
  uz; zs
  refine .call ⟨rfl, by dsimp only [World.env, InD]; omega, by dsimp only [World.env, Rd, InD]; omega⟩ fun t ht => ?_
  have ⟨tm, t0, t1, t2, t3, t4, t5, t6, t7⟩ := ht
  zs
  refine .jmp (hq _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ fun e => by cases e <;> (simp only [t5]; omega))
  all_goals (try (simp only [cond, t0, t1, t2, t3, t4, t5, t6, t7]; omega))
  dsimp only at tm ⊢; rw [tm]
  cpd m)
end Lz4.Decode.Dec
