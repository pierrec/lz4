import Lz4.HC.Lemmas
/-! `hcNext16` and `hcNext32`: the walk along a chain, and the comparison with a candidate. The two have the same blocks, but for how they reach
the tables. -/
namespace Lz4.HC
open Lz4.Fast (low xor64 upd low_spec le_eq xor_ne)
open Lz4.Hc (Match Matches Tabs Found)

variable {W : World} {src : List Byte} {arch : Arch} {C : Lab → List Ln}

/-! ### The end of a call, or of the search for a match -/
/-- With `n` matches from here on. -/
theorem none_ (hC : Is arch W C) (x : Lim W src) {s n} (hn : W.k + n ≤ W.room) (ptr : s.ptr = W.seqs + 12 * (W.k + n)) (q : ∀ i, i < 3 * W.k → s.q i = W.q i)
    (f : Found.Ok W.was src W.si W.low W.sn W.longest (W.room - W.k) ⟨rd s.q W.k n, s.pos, ⟨s.t, s.u⟩⟩) : Runs (machine W.env) C (Post W src) (C .L_none) s := by
  have := x.shq
  zc hC
  all_goals (uz; zs; exact .ret ⟨q, n, by dsimp only; omega, f⟩)
theorem nothing (hC : Is arch W C) (x : Lim W src) {s S p} (f : Fix W src s) (h : Pos W p) (hp : s.pos = p) (t : In W.was src ⟨s.t, s.u⟩ S (p + 1)) :
    Runs (machine W.env) C (Post W src) (C .L_none) s := by
  subst hp
  have := x.k
  exact none_ hC x (n := 0) (by omega) f.ptr f.q ⟨h.ge, h.lt, h.at_, ⟨S, t.ok⟩, t.hashed, Nat.zero_le _, fun _ m => (nomatch m), ⟨_, .nil, fun z => absurd (rd_length.symm.trans z) (by omega)⟩⟩

/-- A match, and what a call after it would find. -/
theorem Post.cons {t p a n o} {q : Nat → Nat} (hk : W.k + 1 < W.room) (hl : W.longest = 3) (m : Match.Ok src ⟨a, n, o⟩) (ha : W.low ≤ a) (hs : W.si ≤ p) (h1 : a ≤ p) (h2 : p ≤ a + n)
    (e0 : q (3 * W.k) = a) (e1 : q (3 * W.k + 1) = n) (e2 : q (3 * W.k + 2) = o) (e : ∀ i, i < 3 * W.k → q i = W.q i) (h : Post (W.after (a + n) q) src t) : Post W src t := by
  obtain ⟨g, k, g0, f1, f2, f3, f4, fh, f5, f6, e', f7, f8⟩ := h
  dsimp only at g g0 f1 f2 f3 f4 fh f5 f6 f7 f8
  have m4 := m.len
  dsimp only at m4
  refine ⟨fun i hi => (g i (by omega)).trans (e i hi), k + 1, by omega, ?_⟩
  rw [rd_cons, g _ (by omega), g _ (by omega), g _ (by omega), e0, e1, e2]
  refine ⟨by dsimp only; omega, f2, fun z => absurd hl z, f4, fh, ?_, ?_, e', .cons ha m f7, fun z => f8 ?_⟩
  · simp only [List.length_cons]; omega
  · intro m' hm
    rcases List.mem_cons.1 hm with rfl | hm
    · dsimp only; omega
    · have := f6 m' hm; rw [hl]; exact this
  · simp only [List.length_cons] at z ⊢; omega

/-- `max(a, b-65536)`, which is before `b` if `a` is. -/
theorem from_max {a b v : Nat} (ha : a < 9223372036854775808) (hb : b < 9223372036854775808) (hv : v = (((b : Int) - ((65536 : Nat) : Int)) % W64).toNat) :
    a ≤ (if less a v = true then v else a) ∧ (a < b → (if less a v = true then v else a) < b) := by
  have l := less_sub ha hb (show 65536 < 9223372036854775808 by decide)
  rw [← hv] at l; rw [l]
  split
  · next w => simp only [decide_eq_true_eq] at w; omega
  · omega

set_option maxHeartbeats 1000000 in
theorem found (hC : Is arch W C) (x : Ctx arch C W src) {s S p} (f : Fix W src s) (h : Pos W p) (hp : s.pos = p) (t : In W.was src ⟨s.t, s.u⟩ S (p + 1)) (b : Best W src p s.best s.off s.back) (ho : s.off ≠ 0) :
    Runs (machine W.env) C (Post W src) (C .L_found) s := by
  subst hp
  have ⟨ax, cx, anc, ptr, lq, mem⟩ := f
  have ⟨_, b1, b2, b3, b4⟩ := b.resolve_left fun z => ho z.1
  have m1 := b4.end_; have m2 := b4.off2
  dsimp only at m1 m2
  have := h.ge; have := h.lt; have := x.sn'; have := x.len; have := x.shq; have xk := x.k; have k1 := x.k1; have := x.l3
  have hC' := hC
  zc hC
  all_goals
    uz; zs
    generalize hq : upd (upd (upd s.q _ _) _ _) _ _ = q'
    have q0 : q' (3 * W.k) = s.pos - s.back := by rw [← hq]; simp only [upd]; (repeat' split) <;> omega
    have q1 : q' (3 * W.k + 1) = s.best := by rw [← hq]; simp only [upd]; (repeat' split) <;> omega
    have q2 : q' (3 * W.k + 2) = s.off := by rw [← hq]; simp only [upd]; (repeat' split) <;> omega
    have q3 : ∀ i, i < 3 * W.k → q' i = W.q i := fun i hi => by rw [← hq, ← lq i hi]; simp only [upd]; (repeat' split) <;> omega
    have one : Found.Ok W.was src W.si W.low W.sn W.longest (W.room - W.k) ⟨rd q' W.k 1, s.pos, ⟨s.t, s.u⟩⟩ := by
      rw [rd_cons, q0, q1, q2]
      refine ⟨h.ge, h.lt, h.at_, ⟨S, t.ok⟩, t.hashed, by simp only [rd, List.range_zero, List.map_nil, List.length_cons, List.length_nil]; omega, fun m hm => ?_, _, .cons (by dsimp only; omega) b4 .nil, fun _ => by dsimp only; omega⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · dsimp only; omega
      · cases hm
    zj a
    · exact none_ hC' x.toLim (n := 1) (by omega) (by dsimp only; omega) q3 one
    zs; zj a'
    · exact none_ hC' x.toLim (n := 1) (by omega) (by dsimp only; omega) q3 one
    have k2 : W.k + 1 < W.room := by omega
    have l3 : W.longest = 3 := Decidable.byContradiction fun z => by have := k1 z; omega
    have L : Lim (W.after (s.pos - s.back + s.best) q') src := by
      have ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14⟩ := x.toLim
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, Nat.le_refl _, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega, k2, fun z => absurd rfl z⟩
    zs
    refine .jmp (Runs.mono (fun t' h' => Post.cons (p := s.pos) k2 l3 b4 (by omega) (by omega) (by omega) (by omega) q0 q1 q2 q3 h') (x.more (s.pos - s.back + s.best) q' _ S (by omega) L ?_))
    refine ⟨⟨ax, cx, rfl, ?_, fun _ _ => rfl, mem⟩, rfl, rfl, rfl, t.mono ?_, ?_⟩ <;> dsimp only <;>
      first | omega | exact (from_max (b := s.pos - s.back + s.best) (by omega) (by omega) (by omega)).1 | exact (from_max (b := s.pos - s.back + s.best) (by omega) (by omega) (by omega)).2 (by omega)

/-- At `search`. -/
structure Srch (arch : Arch) (W : World) (src : List Byte) (s : St) (S : Nat → Prop) : Prop where
  f : Fix W src s
  h : Pos W (posn arch s)
  t : In W.was src ⟨s.t, s.u⟩ S (posn arch s)
  best : s.best = W.longest
  off : s.off = 0
/-- Going on with the search is right, from any later position. -/
abbrev SrchK (arch : Arch) (W : World) (src : List Byte) (C : Lab → List Ln) (p : Nat) : Prop :=
  ∀ s S, Srch arch W src s S → p < posn arch s → Runs (machine W.env) C (Post W src) (C .L_search) s

theorem miss (hC : Is arch W C) (x : Ctx arch C W src) {s S p} (L : SrchK arch W src C p) (f : Fix W src s) (h : Pos W p) (hp : s.pos = p) (t : In W.was src ⟨s.t, s.u⟩ S (p + 1))
    (hb : s.best = W.longest) (ho : s.off = 0) : Runs (machine W.env) C (Post W src) (C .L_miss) s := by
  subst hp
  have ⟨ax, cx, anc, ptr, lq, mem⟩ := f
  have ⟨h1, h2, h3⟩ := h
  have := x.sn'; have := x.len; have := x.lo; have := x.l5
  have hC' := hC
  zc hC
  all_goals
    uz; zs; zj q
    · exact nothing hC' x.toLim ⟨ax, cx, anc, ptr, lq, mem⟩ h rfl t
    zs; zj q'
    · refine L _ S ⟨⟨ax, cx, anc, ptr, lq, mem⟩, ⟨?_, ?_, fun z => absurd (hb.symm.trans q) z⟩, t.mono ?_, hb, ho⟩ ?_ <;> dsimp only [posn] <;> omega
    · exact .jmp (nothing hC' x.toLim ⟨ax, cx, anc, ptr, lq, mem⟩ h rfl t)

theorem walked (hC : Is arch W C) (x : Ctx arch C W src) {s S p} (L : SrchK arch W src C p) (i : Wk W src s S p) : Runs (machine W.env) C (Post W src) (C .L_walked) s := by
  have hC' := hC
  zc hC
  all_goals
    uz; zs; zj q
    · exact found hC' x ⟨i.f.ax, i.f.cx, i.f.anc, i.f.ptr, i.f.q, i.f.mem⟩ i.h i.pos i.t i.b q
    · exact .jmp (miss hC' x L ⟨i.f.ax, i.f.cx, i.f.anc, i.f.ptr, i.f.q, i.f.mem⟩ i.h i.pos i.t ((i.b.resolve_right fun z => z.1 q).2) q)

/-! ### The next candidate -/
/-- At `reject`: `dx` is what comes after the candidate, and `r8` counts the tries. -/
structure Rj (W : World) (src : List Byte) (s : St) (S : Nat → Prop) (p : Nat) : Prop where
  i : Wk W src s S p
  d1 : 1 ≤ s.r8
  d2 : s.r8 < 9223372036854775808
  nx : s.dx = 0 ∨ (S s.dx ∧ s.dx < p)
theorem Rj.of {s s' S p} (r : Rj W src s S p) (e : core s' = core s) (e8 : s'.r8 = s.r8) (eb : s'.dx = s.dx) : Rj W src s' S p :=
  ⟨r.i.of e, e8 ▸ r.d1, e8 ▸ r.d2, eb ▸ r.nx⟩
/-- Going on with the walk is right with fewer tries left. -/
abbrev WalkK (W : World) (src : List Byte) (C : Lab → List Ln) (S : Nat → Prop) (p m : Nat) : Prop :=
  ∀ s, Wk W src s S p → s.r9 = W.slo + p → Cd S p s.bx → s.r8 < m → 1 ≤ s.r8 → Runs (machine W.env) C (Post W src) (C .L_walk) s
/-- And with the next candidate, with `m` tries left. -/
abbrev RejK (W : World) (src : List Byte) (C : Lab → List Ln) (S : Nat → Prop) (p m : Nat) : Prop :=
  ∀ s, Rj W src s S p → s.r9 = W.slo + p → s.r8 = m → Runs (machine W.env) C (Post W src) (C .L_reject) s

theorem reject (hC : Is arch W C) (x : Ctx arch C W src) {S p m} (L : SrchK arch W src C p) (K : WalkK W src C S p m) : RejK W src C S p m := by
  intro s ⟨i, d1, d2, nx⟩ cur hm
  have hC' := hC
  have := i.bound; have := i.h.lt; have := x.sn'; have := x.len
  zc hC
  all_goals
    uz; zs; zj q
    · exact walked hC' x L (i.of rfl)
    zs; zj q'
    · have nx := nx.resolve_left (by omega)
      refine K _ (i.of rfl) cur ⟨nx.1, ?_, nx.2, ?_⟩ ?_ ?_ <;> dsimp only <;> omega
    · exact .jmp (walked hC' x L (i.of rfl))
end Lz4.HC
