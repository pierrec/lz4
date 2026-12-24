import Lz4.Fast.Search
/-! Growing a match backward and forward. -/
namespace Lz4.Fast

variable {arch : Arch} {W : World} {src enc : List Byte} {M : Nat → Byte} {Q : St → Prop} {a p d q : Nat}

/-- A match of `si - q` bytes at `q`, `d` back. -/
structure Ext (arch : Arch) (W : World) (src enc : List Byte) (M : Nat → Byte) (a p d q : Nat) (s : St) : Prop where
  f : Fix arch W src M s
  e : Enc W src enc a s
  aq : a ≤ q
  dq : d ≤ q
  d1 : 1 ≤ d
  d2 : d ≤ 65535
  q12 : q + 12 ≤ src.length
  di : offs arch s = d
  ll : s.ll = q - a
  mb : s.mb = q + 4
  lo : q + 4 ≤ s.si
  hi : s.si ≤ s.sn + 5
  p : p < s.si
  eqs : Eqs src q d (s.si - q)
  t : Tab (W.use = 0) s.t s.u s.si

abbrev DoneK (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (Q : St → Prop) (enc : List Byte) (a p d q : Nat) : Prop :=
  ∀ s, Ext arch W src enc M a p d q s → At arch W Q .L_fwd_done s

/-- `k` more bytes at `x`, which is where the match has got to. -/
theorem Eqs.more (c : Ctx W src M) {s} (f : Fix arch W src M s) {x k : Nat} (h : Eqs src q d (x - q)) (hx : q ≤ x) (hd : d ≤ q) (hl : x + k ≤ src.length)
    (e : ∀ j, j < k → s.m (W.slo + x + j) = s.m (W.slo + (x - d) + j)) : Eqs src q d (x + k - q) := by
  have g := f.eqs c (p := x) (off := d) (n := k) hl (by omega) e
  intro i hi
  by_cases l : i < x - q
  · exact h i l
  · have := g (i - (x - q)) (by omega)
    rw [show x + (i - (x - q)) = q + i by omega] at this
    exact this

/-- `Ext` at `x`, given what has not changed. -/
theorem Ext.to (c : Ctx W src M) {s} (h : Ext arch W src enc M a p d q s) {s'} (f : Fix arch W src M s') (e : Enc W src enc a s') (hd : offs arch s' = offs arch s) (hl : s'.ll = s.ll)
    (hm : s'.mb = s.mb) (ht : s'.t = s.t) (hu : s'.u = s.u) (k : Nat) (hs : s'.si = s.si + k) (hh : s.si + k ≤ s.sn + 5)
    (eq : ∀ j, j < k → s.m (W.slo + s.si + j) = s.m (W.slo + (s.si - d) + j)) : Ext arch W src enc M a p d q s' := by
  have := h.lo; have := h.f.sn; have := f.sn; have := h.p
  exact ⟨f, e, h.aq, h.dq, h.d1, h.d2, h.q12, hd.trans h.di, hl.trans h.ll, hm.trans h.mb, by omega, by omega, by omega,
    by rw [hs]; exact Eqs.more c h.f h.eqs (by omega) h.dq (by omega) eq, by rw [ht, hu, hs]; exact h.t.mono (by omega)⟩

theorem diff8 (c : Ctx W src M) (D : DoneK arch W src M Q enc a p d q) {s} (h : Ext arch W src enc M a p d q s) (hs : s.si + 8 ≤ s.sn)
    (hx : s.r10 = xor64 (le s.m (W.slo + s.si) 8) (le s.m (W.slo + (s.si - d)) 8)) (hn : le s.m (W.slo + s.si) 8 ≠ le s.m (W.slo + (s.si - d)) 8) :
    At arch W Q .L_fwd_diff8 s := by
  have ⟨f, e, aq, dq, d1, d2, q12, di, ll, mb, lo, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have ⟨b1, b2⟩ := xor_bytes hn
  have hz : low (s.r10) / 8 = low (xor64 (le s.m (W.slo + s.si) 8) (le s.m (W.slo + (s.si - d)) 8)) / 8 := by rw [hx]
  have h0 : s.r10 ≠ 0 := by rw [hx]; exact xor_ne hn
  rw [← hz] at b1 b2
  zc
  all_goals
    uz
    refine step h0 ?_
    dsimp only [next, St.set, St.get, St.fl]
    zs
    rw [show (2 : Nat) ^ 3 = 8 from rfl]
    exact .jmp (D _ (h.to c (fx f) (en e) rfl rfl rfl rfl rfl _ rfl (by omega) b2))

theorem loop8 (c : Ctx W src M) (D : DoneK arch W src M Q enc a p d q) (n : Nat) : ∀ {s}, Ext arch W src enc M a p d q s → s.r8 = s.si - d →
    s.r9 = (((s.sn : Int) - 8) % W64).toNat → s.sn < s.si + n → At arch W Q .L_fwd_loop8 s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s h h8 h9 hn
  have ⟨f, e, aq, dq, d1, d2, q12, di, ll, mb, lo, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have hs := less_sub (a := s.si) (b := s.sn) (k := 8) (by omega) (by omega) (by omega)
  rw [show ((8 : Nat) : Int) = 8 from rfl, ← h9] at hs
  zc
  all_goals
    uz; z1
    rw [h8]
    zj h1 <;> rw [hs] at h1
    · exact D _ (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 0 rfl (by omega) (fun _ h => absurd h (by omega)))
    have hl : s.si + 8 ≤ s.sn := by simp only [decide_eq_true_eq] at h1; omega
    zs
    zj h2
    · refine diff8 c D (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 0 rfl (by omega) (fun _ h => absurd h (by omega))) hl ?_ ?_
      · dz; rw [ax]
      · dz; rw [← ax]; exact h2
    · zs
      refine .jmp (ih (n - 8) (by omega) (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 8 rfl (by omega) (by rw [← ax]; exact le_eq h2)) ?_ ?_ ?_)
        <;> dz <;> omega

/-- `fwd_loop32` finds a difference `k` bytes on. -/
def bump (k : Nat) : List Ln := [.i (.add .si .si (.i k)), .jmp .L_fwd_diff8]
theorem diffk (c : Ctx W src M) (D : DoneK arch W src M Q enc a p d q) {s} (k : Nat) (h : Ext arch W src enc M a p d q s) (hs : s.si + k + 8 ≤ s.sn)
    (eq : ∀ j, j < k → s.m (W.slo + s.si + j) = s.m (W.slo + (s.si - d) + j))
    (hx : s.r10 = xor64 (le s.m (W.slo + s.si + k) 8) (le s.m (W.slo + (s.si - d) + k) 8)) (hn : le s.m (W.slo + s.si + k) 8 ≠ le s.m (W.slo + (s.si - d) + k) 8) :
    Runs (machine W.env) (code arch) Q (bump k) s := by
  have := c.shi'; have := c.shi; have := h.f.sn; have := h.lo; have := h.dq
  have f := h.f; have e := h.e
  have r1 : W.slo + s.si + k = W.slo + (s.si + k) := by omega
  have r2 : W.slo + (s.si - d) + k = W.slo + (s.si + k - d) := by omega
  rw [r1, r2] at hx hn
  zc
  all_goals
    dsimp only [bump]; z1
    exact .jmp (diff8 c D (h.to c (fx f) (en e) rfl rfl rfl rfl rfl k rfl (by omega) eq) hs hx hn)

theorem setup8 (c : Ctx W src M) (D : DoneK arch W src M Q enc a p d q) {s} (h : Ext arch W src enc M a p d q s) (h8 : s.r8 = s.si - d) :
    At arch W Q .L_fwd_loop8_setup s := by
  have f := h.f; have e := h.e
  zc <;> (uz; zs)
  all_goals exact .jmp (loop8 c D (s.sn + 1) (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 0 rfl (by have := h.hi; omega) (fun _ h => absurd h (by omega))) h8 rfl (by dz; omega))

theorem loop32 (c : Ctx W src M) (D : DoneK arch W src M Q enc a p d q) (n : Nat) : ∀ {s}, Ext arch W src enc M a p d q s → s.r12 = W.slo + s.si →
    s.r8 = W.slo + (s.si - d) → s.r9 = s.sn - 32 → s.si + 32 ≤ s.sn → s.sn < s.si + n → At arch W Q .L_fwd_loop32 s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s h h12 h8 h9 hl hn
  have ⟨f, e, aq, dq, d1, d2, q12, di, ll, mb, lo, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have nil : ∀ x y : Nat, ∀ j, j < 0 → s.m (x + j) = s.m (y + j) := fun _ _ _ h => absurd h (by omega)
  have T : ∀ {s'}, Fix arch W src M s' → Enc W src enc a s' → offs arch s' = offs arch s → s'.ll = s.ll → s'.mb = s.mb → s'.t = s.t → s'.u = s.u → s'.si = s.si + 0 →
      Ext arch W src enc M a p d q s' := fun f e a b c' d' e' g => h.to c f e a b c' d' e' 0 g (by omega) (nil _ _)
  zc
  all_goals
    uz; z1; rw [h12]; z1; rw [h8]; zs
    zj e1
    · exact diff8 c D (T (fx f) (en e) rfl rfl rfl rfl rfl rfl) (by dz; omega) rfl e1
    have j1 := join (nil _ _) e1
    zs; zj e2
    · exact diffk c D 8 (T (fx f) (en e) rfl rfl rfl rfl rfl rfl) (by dz; omega) j1 rfl e2
    have j2 := join j1 e2
    zs; zj e3
    · exact diffk c D 16 (T (fx f) (en e) rfl rfl rfl rfl rfl rfl) (by dz; omega) j2 rfl e3
    have j3 := join j2 e3
    zs; zj e4
    · exact diffk c D 24 (T (fx f) (en e) rfl rfl rfl rfl rfl rfl) (by dz; omega) j3 rfl e4
    have j4 := join j3 e4
    have hs := less_lt (a := s.si + 32) (b := s.r9) (by omega) (by omega)
    zs
    zj h1 <;> rw [hs] at h1 <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1
    · refine ih (n - 32) (by omega) (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 32 rfl (by omega) j4) ?_ ?_ ?_ ?_ ?_ <;> dz <;> omega
    · zs
      exact .jmp (setup8 c D (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 32 rfl (by omega) j4) (by dz; omega))

set_option maxHeartbeats 400000 in
theorem long (c : Ctx W src M) (D : DoneK arch W src M Q enc a p d q) {s} (h : Ext arch W src enc M a p d q s) (h8 : s.r8 = s.si - d)
    (h9 : s.r9 = (((s.sn : Int) - 8) % W64).toNat) (hl : s.si + 8 ≤ s.sn) (e1 : le s.m (W.slo + s.si) 8 = le s.m (W.slo + (s.si - d)) 8) :
    At arch W Q .L_fwd_long s := by
  have ⟨f, e, aq, dq, d1, d2, q12, di, ll, mb, lo, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have j1 := join (k := 0) (fun _ h => absurd h (by omega)) e1
  have hs := less_sub (a := s.si + 8) (b := s.sn) (k := 8) (by omega) (by omega) (by omega)
  rw [show ((8 : Nat) : Int) = 8 from rfl, ← h9] at hs
  zc
  all_goals
    uz; zs
    zj h1 <;> rw [hs] at h1 <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1
    · exact D _ (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 8 rfl (by omega) j1)
    have hl2 : s.si + 16 ≤ s.sn := by omega
    have r1 : W.slo + (s.si + 8) = W.slo + s.si + 8 := by omega
    have r2 : W.slo + (s.si - d + 8) = W.slo + (s.si - d) + 8 := by omega
    rw [h8]
    zs
    rw [ax, r1, r2]
    zj e2
    · have r3 : W.slo + (s.si - d) + 8 = W.slo + (s.si + 8 - d) := by omega
      rw [r3] at e2 ⊢
      exact diff8 c D (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 8 rfl (by omega) j1) (by dz; omega) rfl e2
    have j2 := join j1 e2
    have hs := less_sub (a := s.si + 8 + 8) (b := s.sn) (k := 32) (by omega) (by omega) (by omega)
    generalize h10 : (((s.sn : Int) - ((32 : Nat) : Int)) % W64).toNat = r at hs
    zs
    rw [h10]
    zj h2 <;> rw [hs] at h2 <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h2
    · exact setup8 c D (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 16 rfl (by omega) j2) (by dz; omega)
    · zs
      refine .jmp (loop32 c D (s.sn + 1) (h.to c (fx f) (en e) rfl rfl rfl rfl rfl 16 rfl (by omega) j2) ?_ ?_ ?_ ?_ ?_) <;> dz <;> omega

/-- After `back_loop`: the match starts at `q`. -/
structure Back (arch : Arch) (W : World) (src enc : List Byte) (M : Nat → Byte) (a p d n : Nat) (s : St) : Prop where
  f : Fix arch W src M s
  e : Enc W src enc a s
  aq : a ≤ s.si
  dq : d ≤ s.si
  d1 : 1 ≤ d
  d2 : d ≤ 65535
  q12 : s.si + 12 ≤ src.length
  di : offs arch s = d
  r8 : s.r8 = 4 + n
  r9 : s.r9 = s.si - d
  hi : s.si + 4 + n ≤ s.sn + 5
  p : p < s.si + 4 + n
  eqs : Eqs src s.si d (4 + n)
  t : Tab (W.use = 0) s.t s.u (s.si + 4 + n)

theorem back_done (c : Ctx W src M) (D : ∀ q, DoneK arch W src M Q enc a p d q) {s n} (h : Back arch W src enc M a p d n s) :
    At arch W Q .L_back_done s := by
  have ⟨f, e, aq, dq, d1, d2, q12, di, h8, h9, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have hs := less_sub (a := s.si + (4 + n)) (b := s.sn) (k := 8) (by omega) (by omega) (by omega)
  generalize h10 : (((s.sn : Int) - ((8 : Nat) : Int)) % W64).toNat = r at hs
  have X : ∀ {s'}, Fix arch W src M s' → Enc W src enc a s' → offs arch s' = d → s'.ll = s.si - a → s'.mb = s.si + 4 → s'.t = s.t → s'.u = s.u →
      s'.si = s.si + (4 + n) → Ext arch W src enc M a p d s.si s' := fun f e a b c' d' e' g =>
    ⟨f, e, aq, dq, d1, d2, q12, a, b, c', by omega, by have := f.sn; omega, by omega, by rw [g, Nat.add_sub_cancel_left]; exact eqs,
      by rw [d', e', g, ← Nat.add_assoc]; exact t⟩
  zc
  all_goals
    uz; z1; z1; z1; z1; z1; rw [h8, di]; zs
    rw [h10]
    zj h1 <;> rw [hs] at h1 <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1
    · exact D _ _ (X (fx f) (en e) rfl (by dz; omega) rfl rfl rfl rfl)
    zs
    rw [ax]
    zj h2
    · exact long c (D _) (X (fx f) (en e) rfl (by dz; omega) rfl rfl rfl rfl) rfl h10.symm (by dz; omega) h2
    · exact .jmp (diff8 c (D _) (X (fx f) (en e) rfl (by dz; omega) rfl rfl rfl rfl) (by dz; omega) rfl h2)

theorem back_loop (c : Ctx W src M) (D : ∀ q, DoneK arch W src M Q enc a p d q) (k : Nat) : ∀ {s n}, Back arch W src enc M a p d n s → s.si < k →
    At arch W Q .L_back_loop s := by
  induction k with
  | zero => intro s n _ h; omega
  | succ k ih =>
  intro s n h hk
  have ⟨f, e, aq, dq, d1, d2, q12, di, h8, h9, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have S : ∀ {s'}, Fix arch W src M s' → Enc W src enc a s' → offs arch s' = d → s'.r8 = 4 + n → s'.r9 = s.si - d → s'.t = s.t → s'.u = s.u →
      s'.si = s.si → At arch W Q .L_back_done s' := fun f e a b c' d' e' g =>
    back_done c D (n := n) ⟨f, e, by omega, by omega, d1, d2, by omega, a, b, by omega, by have := f.sn; omega, by omega, g ▸ eqs, by rw [d', e', g]; exact t⟩
  zc
  all_goals
    uz; zs
    zj h1
    · exact S (fx f) (en e) di h8 h9 rfl rfl rfl
    zs
    zj h2
    · exact S (fx f) (en e) di h8 h9 rfl rfl rfl
    zs
    zj h3
    · exact S (fx f) (en e) di h8 h9 rfl rfl rfl
    zs
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (le_lt _ _ 1) (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans (le_lt _ _ 1) (by decide)), h9, ax,
      show W.slo + s.si - 1 = W.slo + (s.si - 1) by omega, show W.slo + (s.si - d) - 1 = W.slo + (s.si - 1 - d) by omega] at h3
    have g := f.eqs c (p := s.si - 1) (off := d) (n := 1) (by omega) (by omega) (le_eq h3)
    refine .jmp (ih (n := n + 1) ⟨fx f, en e, ?_, ?_, d1, d2, ?_, di, ?_, ?_, ?_, ?_, fun i hi => ?_, t.mono ?_⟩ ?_) <;> dsimp only at * <;> try omega
    by_cases l : i = 0
    · subst l; exact g 0 (by omega)
    · have := eqs (i - 1) (by omega)
      rw [show s.si + (i - 1) = s.si - 1 + i by omega] at this; exact this

theorem match_found (c : Ctx W src M) (D : ∀ d q, DoneK arch W src M Q enc a p d q) {s} (h : Found arch W src enc M a p s) :
    At arch W Q .L_match_found s := by
  have ⟨f, e, lo, hi, pp, o1, o2, o3, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.shi'; have := c.shi; have := c.stop'
  zc
  all_goals
    uz; zs
    refine .jmp (back_loop c (D _) (s.si + 1) (n := 0) ⟨fx f, en e, lo, o3, o1, o2, ?_, rfl, rfl, rfl, ?_, ?_, eqs, t.mono ?_⟩ ?_) <;> dz <;> omega
end Lz4.Fast
