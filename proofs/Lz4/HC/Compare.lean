import Lz4.HC.Walk
/-! `hcNext16` and `hcNext32`: the comparison with a candidate, forward and then back. -/
namespace Lz4.HC
open Lz4.Fast (low xor64 upd low_spec le_eq xor_ne)
open Lz4.Hc (Match Matches Tabs Found)

variable {W : World} {src : List Byte} {arch : Arch} {C : Lab → List Ln}

/-! ### A better match -/
/-- With a candidate `c`, which has the 4 bytes that a better match needs. -/
structure Cmp (W : World) (src : List Byte) (s : St) (S : Nat → Prop) (p c : Nat) : Prop where
  r : Rj W src s S p
  cd : Cd S p c
  q : ∀ j, j < 4 → s.m (W.slo + p + tailAt W p s.best + j) = s.m (W.slo + c + tailAt W p s.best + j)
theorem Cmp.of {s s' S p c} (r : Cmp W src s S p c) (e : core s' = core s) (e8 : s'.r8 = s.r8) (eb : s'.dx = s.dx) : Cmp W src s' S p c := by
  have e' := e
  simp only [core, Prod.mk.injEq] at e'
  exact ⟨r.r.of e e8 eb, r.cd, by rw [e'.1.2.2.2.2.2, e'.2.1.2.2.2.1]; exact r.q⟩
/-- A match that is longer has at least 4 bytes from `p` on, if `n` is where it ends, or is 4 or more. -/
theorem Cmp.four {s S p c n b} (r : Cmp W src s S p c) (x : Ctx arch C W src) (hb : b ≤ p - W.low) (h : s.best < n + b)
    (d : n < 4 → s.m (W.slo + p + n) ≠ s.m (W.slo + c + n)) : 4 ≤ n := by
  refine Nat.le_of_not_lt fun l => ?_
  by_cases e : tailAt W p s.best = 0
  · have := r.q n l; rw [e] at this; exact d l this
  · dsimp only [tailAt] at e; omega

set_option maxHeartbeats 1000000 in
/-- What the comparison goes on to: the next candidate, or the end. -/
theorem better (hC : Is arch W C) (x : Ctx arch C W src) {s S p c n b} (K : RejK W src C S p s.r8) (r : Cmp W src s S p c) (cur : s.r9 = W.slo + p) (bx : s.bx = W.slo + c)
    (e1 : s.r11 = n) (e2 : s.r12 = b) (e3 : s.r13 = n + b) (h1 : Same W s.m p c n) (h2 : Back W s.m p c b) (hb : b ≤ p - W.low) (hc : b ≤ c) (hn : s.best < n + b)
    (h4 : 4 ≤ n) (mx : n ≤ maxLen W.sn p) : Runs (machine W.env) C (Post W src) (C .L_better) s := by
  have hC' := hC
  have ⟨⟨i, d1, d2, nx⟩, cd, q⟩ := r
  have ⟨f, h, pos, t, be, ge, le, mx', mb, bound, r10, si⟩ := i
  have ⟨ax, cx, anc, ptr, lq, mem⟩ := f
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := x.lo; have := h.ge; have := h.lt; have := x.l3
  have ⟨_, c1, c2, c3⟩ := cd
  have M := mat x.toLim f h.lt h1 h2 cd hc h4 mx
  have mxd : maxLen W.sn p ≤ W.sn - p + 7 := by unfold maxLen; omega
  have B : Best W src p s.r13 (p - c) s.r12 := .inr ⟨by omega, by omega, by omega, by omega, by rw [e2, e3]; exact M⟩
  have oe : s.r9 - s.bx = p - c := by omega
  zc hC
  all_goals
    uz; zs; rw [oe]; zj a
    · exact found hC' x ⟨ax, cx, anc, ptr, lq, mem⟩ h pos t B (by dsimp only; omega)
    zs; zj a'
    · refine K _ ⟨⟨⟨ax, cx, anc, ptr, lq, mem⟩, h, pos, t, B, ?_, ?_, mx', mb, bound, ?_, ?_⟩, d1, d2, nx⟩ cur rfl <;> dsimp only
      · omega
      · omega
      · rw [r10]; dsimp only [tailAt]; omega
      · rw [si]; exact congrArg (fun a => Lz4.le s.m a 4) (by dsimp only [tailAt]; omega)
    · zs
      refine .jmp (K _ ⟨⟨⟨ax, cx, anc, ptr, lq, mem⟩, h, pos, t, B, ?_, ?_, mx', mb, bound, ?_, ?_⟩, d1, d2, nx⟩ cur rfl) <;> dsimp only
      · omega
      · omega
      · dsimp only [tailAt]; omega
      · exact congrArg (fun a => Lz4.le s.m a 4) (by dsimp only [tailAt]; omega)

/-! ### Back -/
/-- `n` bytes from `p` on match, `k` before it do, and `bx` and `r9` are back by as many. -/
structure Bk (W : World) (src : List Byte) (s : St) (S : Nat → Prop) (p c n k : Nat) : Prop where
  r : Cmp W src s S p c
  cur : s.r9 = W.slo + p - k
  bx : s.bx = W.slo + c - k
  e1 : s.r11 = n
  h1 : Same W s.m p c n
  h2 : Back W s.m p c k
  mx : n ≤ maxLen W.sn p
  d : n < 4 → s.m (W.slo + p + n) ≠ s.m (W.slo + c + n)
  hb : k ≤ p - W.low
  hc : k ≤ c

theorem backDone (hC : Is arch W C) (x : Ctx arch C W src) {s S p c n k} (K : RejK W src C S p s.r8) (b : Bk W src s S p c n k) :
    Runs (machine W.env) C (Post W src) (C .L_backDone) s := by
  have hC' := hC
  have ⟨r, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ := b
  have cd := r.cd; have i := r.r.i; have ax := i.f.ax; have pos := i.pos
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := i.h.lt; have := cd.lt; have := i.le; have := x.lo
  have mxd : maxLen W.sn p ≤ W.sn - p + 7 := by unfold maxLen; omega
  have e : s.pos + s.ax - s.r9 = k := by omega
  zc hC
  all_goals
    uz; zs; rw [e]; zj q
    · exact K _ (r.r.of rfl rfl rfl) (by dsimp only; omega) rfl
    · refine .jmp (better hC' x (n := n) (b := k) K (r.of rfl rfl rfl) ?_ ?_ e1 rfl (by dsimp only; omega) h1 h2 hb hc ?_ (r.four x hb ?_ d) mx) <;> (try dsimp only) <;> omega

theorem Back.app {m p c k l} (h : Back W m p c k) (g : ∀ i, i < l → m (W.slo + c - (k + i + 1)) = m (W.slo + p - (k + i + 1))) : Back W m p c (k + l) := by
  intro i hi
  by_cases w : i < k
  · exact h i w
  · have := g (i - k) (by omega); rw [show k + (i - k) + 1 = i + 1 by omega] at this; exact this.symm
theorem Back.none {m p c} : Back W m p c 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- `r13` is how many more bytes may match. -/
structure Left (W : World) (s : St) (p c k : Nat) : Prop where
  l1 : k + s.r13 ≤ p - W.low
  l2 : k + s.r13 ≤ c

set_option maxHeartbeats 1000000 in
theorem backByte (hC : Is arch W C) (x : Ctx arch C W src) {S p c n} (z : Nat) : ∀ {s k}, RejK W src C S p s.r8 → Bk W src s S p c n k → s.r13 = z + 1 → Left W s p c k →
    Runs (machine W.env) C (Post W src) (C .L_backByte) s := by
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro s k K b hz ⟨l1, l2⟩
  have hC' := hC
  have ⟨r, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ := b
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt
  zc hC
  all_goals
    uz; zs; zj q
    · exact backDone hC' x K ⟨r.of rfl rfl rfl, cur, bx, e1, h1, h2, mx, d, hb, hc⟩
    have h2' : Back W s.m p c (k + 1) := h2.app fun i hi => by
      have := le_eq q 0 (by decide)
      rwa [show s.bx - 1 + 0 = W.slo + c - (k + i + 1) by omega, show s.r9 - 1 + 0 = W.slo + p - (k + i + 1) by omega] at this
    zs; zj q'
    · exact ih (z - 1) (by omega) (k := k + 1) K ⟨r.of rfl rfl rfl, by dsimp only; omega, by dsimp only; omega, e1, h1, h2', mx, d, by omega, by omega⟩ (by dsimp only; omega)
        ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact .jmp (backDone hC' x (k := k + 1) K ⟨r.of rfl rfl rfl, by dsimp only; omega, by dsimp only; omega, e1, h1, h2', mx, d, by omega, by omega⟩)

theorem back1 (hC : Is arch W C) (x : Ctx arch C W src) {s S p c n k} (K : RejK W src C S p s.r8) (b : Bk W src s S p c n k) (l : Left W s p c k) :
    Runs (machine W.env) C (Post W src) (C .L_back1) s := by
  have hC' := hC
  have ⟨r, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ := b
  zc hC
  all_goals
    uz; zs; zj q
    · exact backDone hC' x K ⟨r.of rfl rfl rfl, cur, bx, e1, h1, h2, mx, d, hb, hc⟩
    · exact .jmp (backByte hC' x (s.r13 - 1) K ⟨r.of rfl rfl rfl, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ (by dsimp only; omega) ⟨l.l1, l.l2⟩)

theorem backDiffer (hC : Is arch W C) (x : Ctx arch C W src) {s S p c n k} (K : RejK W src C S p s.r8) (b : Bk W src s S p c n k) (l1 : k + 8 ≤ p - W.low) (l2 : k + 8 ≤ c)
    (hn : Lz4.le s.m (W.slo + c - k - 8) 8 ≠ Lz4.le s.m (W.slo + p - k - 8) 8) (e : s.r12 = xor64 (Lz4.le s.m (W.slo + c - k - 8) 8) (Lz4.le s.m (W.slo + p - k - 8) 8)) :
    Runs (machine W.env) C (Post W src) (C .L_backDiffer) s := by
  have hC' := hC
  have ⟨r, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ := b
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt
  have nz : s.r12 ≠ 0 := by rw [e]; exact xor_ne hn
  have ⟨a1, a2⟩ := xor_high hn
  rw [← e] at a1 a2
  have h2' : Back W s.m p c (k + high s.r12 / 8) := h2.app fun i hi => by
    have := a2 i hi
    rwa [show W.slo + c - k - 8 + (7 - i) = W.slo + c - (k + i + 1) by omega, show W.slo + p - k - 8 + (7 - i) = W.slo + p - (k + i + 1) by omega] at this
  zc hC
  all_goals
    uz; z1; z1
    rw [show (2 : Nat) ^ 3 = 8 from rfl]
    generalize high s.r12 / 8 = l at *
    zs
    exact .jmp (backDone hC' x (k := k + l) K ⟨r.of rfl rfl rfl, by dsimp only; omega, by dsimp only; omega, e1, h1, h2', mx, d, by omega, by omega⟩)

set_option maxHeartbeats 1000000 in
theorem back8 (hC : Is arch W C) (x : Ctx arch C W src) {S p c n} (z : Nat) : ∀ {s k}, RejK W src C S p s.r8 → Bk W src s S p c n k → s.r13 = z → Left W s p c k →
    Runs (machine W.env) C (Post W src) (C .L_back8) s := by
  induction z using Nat.strongRecOn with
  | _ z ih =>
  intro s k K b hz ⟨l1, l2⟩
  have hC' := hC
  have ⟨r, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ := b
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt
  zc hC
  all_goals
    uz; zs; zj q
    · exact back1 hC' x K ⟨r.of rfl rfl rfl, cur, bx, e1, h1, h2, mx, d, hb, hc⟩ ⟨l1, l2⟩
    zs; rw [bx, cur]; zj q'
    · exact backDiffer hC' x (k := k) K ⟨r.of rfl rfl rfl, rfl, rfl, e1, h1, h2, mx, d, hb, hc⟩ (by omega) (by omega) q' rfl
    have h2' : Back W s.m p c (k + 8) := h2.app fun i hi => by
      have := le_eq q' (7 - i) (by omega)
      rwa [show W.slo + c - k - 8 + (7 - i) = W.slo + c - (k + i + 1) by omega, show W.slo + p - k - 8 + (7 - i) = W.slo + p - (k + i + 1) by omega] at this
    zs
    exact .jmp (ih (z - 8) (by omega) (k := k + 8) K ⟨r.of rfl rfl rfl, by dsimp only; omega, by dsimp only; omega, e1, h1, h2', mx, d, by omega, by omega⟩ (by dsimp only; omega)
      ⟨by dsimp only; omega, by dsimp only; omega⟩)

theorem backward (hC : Is arch W C) (x : Ctx arch C W src) {s S p c n} (K : RejK W src C S p s.r8) (r : Cmp W src s S p c) (cur : s.r9 = W.slo + p) (bx : s.bx = W.slo + c)
    (e1 : s.r11 = n) (h1 : Same W s.m p c n) (mx : n ≤ maxLen W.sn p) (d : n < 4 → s.m (W.slo + p + n) ≠ s.m (W.slo + c + n)) :
    Runs (machine W.env) C (Post W src) (C .L_backward) s := by
  have hC' := hC
  have ax := r.r.i.f.ax; have mb := r.r.i.mb
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt
  zc hC
  all_goals
    uz; zs; rw [csel_min (by omega) (by omega)]
    refine .jmp (back8 hC' x _ (k := 0) K ⟨r.of rfl rfl rfl, cur, bx, e1, h1, .none, mx, d, Nat.zero_le _, Nat.zero_le _⟩ rfl ⟨?_, ?_⟩) <;> dsimp only <;> omega

/-! ### Forward -/
theorem differ (hC : Is arch W C) (x : Ctx arch C W src) {s S p c a} (K : RejK W src C S p s.r8) (r : Cmp W src s S p c) (cur : s.r9 = W.slo + p) (bx : s.bx = W.slo + c)
    (e1 : s.r11 = a) (h1 : Same W s.m p c a) (a8 : a % 8 = 0) (mx : a < maxLen W.sn p) (hn : Lz4.le s.m (W.slo + c + a) 8 ≠ Lz4.le s.m (W.slo + p + a) 8)
    (e : s.r12 = xor64 (Lz4.le s.m (W.slo + c + a) 8) (Lz4.le s.m (W.slo + p + a) 8)) : Runs (machine W.env) C (Post W src) (C .L_differ) s := by
  have hC' := hC
  have mb := r.r.i.mb
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt; have := r.r.i.le
  have nz : s.r12 ≠ 0 := by rw [e]; exact xor_ne hn
  have ⟨a1, a2⟩ := Lz4.Fast.xor_bytes hn
  have a3 := xor_diff hn
  rw [← e] at a1 a2 a3
  have mxd : maxLen W.sn p % 8 = 0 ∧ maxLen W.sn p ≤ W.sn - p + 7 := by unfold maxLen; omega
  have h1' : Same W s.m p c (a + low s.r12 / 8) := fun j hj => by
    by_cases w : j < a
    · exact h1 j w
    · have := a2 (j - a) (by omega)
      rw [show W.slo + c + a + (j - a) = W.slo + c + j by omega, show W.slo + p + a + (j - a) = W.slo + p + j by omega] at this
      exact this.symm
  zc hC
  all_goals
    uz; z1; z1
    rw [show (2 : Nat) ^ 3 = 8 from rfl]
    generalize low s.r12 / 8 = l at *
    have a3' : s.m (W.slo + p + (a + l)) ≠ s.m (W.slo + c + (a + l)) := by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact a3.symm
    zs; zj q
    · exact K _ (r.r.of rfl rfl rfl) cur rfl
    · exact .jmp (backward hC' x (n := a + l) K (r.of rfl rfl rfl) cur bx (by dsimp only; omega) h1' (by omega) fun _ => a3')

set_option maxHeartbeats 1000000 in
theorem compare8 (hC : Is arch W C) (x : Ctx arch C W src) {S p c} (z : Nat) : ∀ {s}, RejK W src C S p s.r8 → Cmp W src s S p c → s.r9 = W.slo + p → s.bx = W.slo + c →
    Same W s.m p c s.r11 → s.r11 % 8 = 0 → s.r11 < maxLen W.sn p → maxLen W.sn p < s.r11 + z → Runs (machine W.env) C (Post W src) (C .L_compare8) s := by
  induction z with
  | zero => intros; omega
  | succ z ih =>
  intro s K r cur bx h1 a8 mx hz
  have hC' := hC
  have mx' := r.r.i.mx
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt
  have mxd : maxLen W.sn p % 8 = 0 ∧ maxLen W.sn p ≤ W.sn - p + 7 := by unfold maxLen; omega
  zc hC
  all_goals
    uz; zs; rw [bx, cur]; zj q
    · exact differ hC' x (a := s.r11) K (r.of rfl rfl rfl) rfl rfl rfl h1 a8 mx q rfl
    have h1' : Same W s.m p c (s.r11 + 8) := fun j hj => by
      by_cases w : j < s.r11
      · exact h1 j w
      · have := le_eq q (j - s.r11) (by omega)
        rw [show W.slo + c + s.r11 + (j - s.r11) = W.slo + c + j by omega, show W.slo + p + s.r11 + (j - s.r11) = W.slo + p + j by omega] at this
        exact this.symm
    zs; zj q'
    · exact ih K (r.of rfl rfl rfl) rfl rfl h1' (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · exact .jmp (backward hC' x (n := s.r11 + 8) K (r.of rfl rfl rfl) rfl rfl rfl h1' (by omega) fun _ => by omega)

theorem long (hC : Is arch W C) (x : Ctx arch C W src) {s S p c} (K : RejK W src C S p s.r8) (r : Cmp W src s S p c) (cur : s.r9 = W.slo + p) (bx : s.bx = W.slo + c) :
    Runs (machine W.env) C (Post W src) (C .L_long) s := by
  have hC' := hC
  have := r.r.i.h.lt
  have : 8 ≤ maxLen W.sn p := by unfold maxLen; omega
  zc hC
  all_goals
    uz; zs
    refine .jmp (compare8 hC' x (maxLen W.sn p + 1) K (r.of rfl rfl rfl) cur bx (fun _ h => absurd h (Nat.not_lt_zero _)) rfl ?_ ?_) <;> dsimp only <;> omega
theorem first (hC : Is arch W C) (x : Ctx arch C W src) {s S p c} (K : RejK W src C S p s.r8) (r : Cmp W src s S p c) (cur : s.r9 = W.slo + p) (bx : s.bx = c) :
    Runs (machine W.env) C (Post W src) (C .L_first) s := by
  have hC' := hC
  have ax := r.r.i.f.ax
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt
  zc hC
  all_goals (uz; zs; exact .jmp (long hC' x K (r.of rfl rfl rfl) cur (by dsimp only; omega)))

set_option maxHeartbeats 1000000 in
theorem compare (hC : Is arch W C) (x : Ctx arch C W src) {s S p c} (K : RejK W src C S p s.r8) (r : Cmp W src s S p c) (cur : s.r9 = W.slo + p) (bx : s.bx = c) :
    Runs (machine W.env) C (Post W src) (C .L_compare) s := by
  have hC' := hC
  have ax := r.r.i.f.ax; have mb := r.r.i.mb
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := r.r.i.h.lt; have := r.cd.lt; have := r.r.i.le
  have m8 : 8 ≤ maxLen W.sn p := by unfold maxLen; omega
  zc hC
  all_goals
    uz; zs; zj q
    · exact first hC' x K (r.of rfl rfl rfl) cur bx
    zs; rw [ax, bx, cur]; zj q1
    · exact long hC' x K (r.of (by simp only [core, ax]) rfl rfl) rfl rfl
    zs; zj q2
    · exact long hC' x K (r.of (by simp only [core, ax]) rfl rfl) rfl rfl
    have ⟨a1, a2⟩ := Lz4.Fast.xor_bytes q1
    have a3 := xor_diff q1
    have a4 := xor_ne q1
    have ⟨b1, b2⟩ := xor_high q2
    have b4 := xor_ne q2
    generalize xor64 (Lz4.le s.m (W.slo + c) 8) _ = v at *
    generalize xor64 (Lz4.le s.m (W.slo + c - 8) 8) _ = u at *
    z1; z1; z1; z1
    rw [show (2 : Nat) ^ 3 = 8 from rfl]
    generalize low v / 8 = l at *
    generalize high u / 8 = k at *
    zs; rw [csel_min (by omega) (by omega)]; zj q3
    · exact K _ (r.r.of (by simp only [core, ax]) rfl rfl) rfl rfl
    have h1 : Same W s.m p c l := fun j hj => (a2 j hj).symm
    have h2 : Back W s.m p c (min k s.mb) := fun j hj => by
      have := b2 j (by omega)
      rw [show W.slo + c - 8 + (7 - j) = W.slo + c - (j + 1) by omega, show W.slo + p - 8 + (7 - j) = W.slo + p - (j + 1) by omega] at this; exact this.symm
    exact .jmp (better hC' x (n := l) (b := min k s.mb) K (r.of (by simp only [core, ax]) rfl rfl) rfl rfl rfl rfl (by dsimp only; omega) h1 h2 (by omega) (by omega) (by dsimp only; omega)
      (r.four x (b := min k s.mb) (by omega) (by omega) fun _ => a3.symm) (by omega))
end Lz4.HC
