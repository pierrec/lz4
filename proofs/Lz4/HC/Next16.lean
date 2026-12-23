import Lz4.HC.Walk
/-! `hcNext16`: the walk along a chain, the comparison, and the search. -/
namespace Lz4.HC
open Lz4.Fast (low xor64 upd low_spec le_eq xor_ne)
open Lz4.Hc (Match Matches Tabs lim maxLen)

variable {W : World} {src : List Byte}

theorem walked16 (c : Ctx W src) (hw : W.w = 2) {s k a S p n} (L : SrchK W src (code16 arch) p) (i : Wk W src s k a S p n) : Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_walked) s := by
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ := i
  zc
  all_goals
    uz; zs; zj q
    · exact fin (.inl ⟨rfl, hw⟩) c L ⟨ax, dx, hash, sn, depth, sm⟩ ⟨anc, ptr, ml⟩ hk h ⟨b1, b2, b3, b4, b5, b6⟩ (by omega) t
    · exact .jmp (miss (.inl rfl) c L ⟨ax, dx, hash, sn, depth, sm⟩ ⟨anc, ptr, ml⟩ hk b1 h b2 t)

/-- Going on with the walk is right with fewer tries left. -/
abbrev WalkK (arch : Arch) (W : World) (src : List Byte) (k a : Nat) (S : Nat → Prop) (p m : Nat) : Prop :=
  ∀ s n, Wk W src s k a S p n → Cd S p s.cx → s.di < m → 1 ≤ s.di → Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_walk) s

theorem reject16 (c : Ctx W src) (hw : W.w = 2) {s k a S p n} (L : SrchK W src (code16 arch) p) (K : WalkK arch W src k a S p s.di) (i : Wk W src s k a S p n)
    (hd : 1 ≤ s.di) (hd' : s.di < 9223372036854775808) (hc : s.r10 = 0 ∨ Cd S p s.r10) : Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_reject) s := by
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ := i
  zc
  all_goals
    uz; zs; zj q
    · exact walked16 c hw L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩
    zs; zj q'
    · exact K _ n ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ (hc.resolve_left q') (by dsimp only; omega) (by dsimp only; omega)
    · exact .jmp (walked16 c hw L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩)

set_option maxHeartbeats 400000 in
theorem compare16 (x : Ctx W src) (hw : W.w = 2) {k a S p n c} (hc : Cd S p c) (L : SrchK W src (code16 arch) p) (z : Nat) : ∀ {s}, WalkK arch W src k a S p s.di → Wk W src s k a S p n →
    1 ≤ s.di → s.di < 9223372036854775808 → (s.r10 = 0 ∨ Cd S p s.r10) → s.cx = W.slo + c → s.r11 % 8 = 0 → s.r11 < maxLen W.sn p → maxLen W.sn p < s.r11 + z →
    Same W p c s.r11 → (n = 0 → Same W p c 4) → Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_compare8) s := by
  induction z with
  | zero => intros; omega
  | succ z ih =>
  intro s K i hd hd' hc' e1 e2 e3 e4 e5 e6
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ := i
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'
  have ⟨_, c1, c2, c3⟩ := hc
  have mxd : maxLen W.sn p % 8 = 0 ∧ maxLen W.sn p ≤ W.sn - p + 7 := by unfold maxLen; omega
  zc
  all_goals
    uz; zs; rw [e1, rp]; zj q
    · -- a byte differs
      have ⟨l1, l2⟩ := Lz4.Fast.xor_bytes q
      have l3 := xor_diff q
      have l4 := xor_ne q
      uz; zs
      rw [show (2 : Nat) ^ 3 = 8 from rfl]
      generalize low (xor64 _ _) / 8 = l at *
      zs
      have sa : Same W p c (s.r11 + l) := by
        intro j hj
        by_cases w : j < s.r11
        · exact e5 j w
        · have := l2 (j - s.r11) (by omega)
          rw [show W.slo + c + s.r11 + (j - s.r11) = W.slo + c + j by omega, show W.slo + p + s.r11 + (j - s.r11) = W.slo + p + j by omega] at this
          exact this.symm
      have l5 : n = 0 → 4 ≤ s.r11 + l := by
        intro w; refine Nat.le_of_not_lt fun v => l3 ?_
        have := e6 w (s.r11 + l) v
        rw [← Nat.add_assoc, ← Nat.add_assoc] at this; exact this.symm
      have lm : s.r11 + l < maxLen W.sn p := by omega
      zj q'
      · exact reject16 x hw L K ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rfl, tail⟩ hd hd' hc'
      · have l6 : 4 ≤ s.r11 + l := by
          by_cases w : n = 0
          · exact l5 w
          · have := b5 w; omega
        zs
        refine .jmp (reject16 x hw L (n := s.r11 + l) K ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, rfl, by omega, fun _ => l6, fun _ => ?_⟩, lm, mx, t, rfl, .inr ⟨by omega, ?_⟩⟩ hd hd' hc')
        · dsimp only; rw [show W.slo + p - (W.slo + c) = p - c by omega]; exact sa.mat x hc (by omega)
        · dsimp only; omega
    have sa : Same W p c (s.r11 + 8) := by
      intro j hj
      by_cases w : j < s.r11
      · exact e5 j w
      · have := le_eq q (j - s.r11) (by omega)
        rw [show W.slo + c + s.r11 + (j - s.r11) = W.slo + c + j by omega, show W.slo + p + s.r11 + (j - s.r11) = W.slo + p + j by omega] at this
        exact this.symm
    zs; rw [mx]; zj q'
    · exact ih K ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, rfl, t, rfl, tail⟩ hd hd' hc' rfl (by dsimp only; omega) q' (by dsimp only; omega) sa e6
    · zs
      have e : s.r11 + 8 = maxLen W.sn p := by omega
      refine .jmp (fin (.inl ⟨rfl, hw⟩) x (n := s.r11 + 8) L ⟨ax, dx, hash, sn, depth, sm⟩ ⟨anc, ptr, ml⟩ hk h ⟨b1, b2, rfl, by omega, fun _ => by omega, fun _ => ?_⟩ (by omega) t)
      dsimp only; rw [show W.slo + p - (W.slo + c) = p - c by omega]; exact sa.mat x hc (by omega)

theorem walk16 (x : Ctx W src) (hw : W.w = 2) {k a S p} (L : SrchK W src (code16 arch) p) (m : Nat) (hm : m ≤ 9223372036854775808) : WalkK arch W src k a S p m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro s n i hc hd hd1
  have K : WalkK arch W src k a S p s.di := ih _ hd (by omega)
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ := i
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'
  have ⟨c0, c1, c2, c3⟩ := hc
  have ft := x.fit; rw [hw] at ft
  have mxd : maxLen W.sn p % 8 = 0 ∧ maxLen W.sn p ≤ W.sn - p + 7 := by unfold maxLen; omega
  have nx := next_cd t hc
  rw [show s.cx % 65536 = s.cx by omega] at nx
  have hc' : s.u s.cx = 0 ∨ Cd S p (s.u s.cx) := by
    by_cases w : s.u s.cx = 0
    · exact .inl w
    · have := nx.resolve_left w; exact .inr ⟨this.1, by omega, by omega, by omega⟩
  have rb : W.slo ≤ s.r9 ∧ s.r9 ≤ W.slo + (W.sn - p) + 7 := by
    rcases tail with ⟨_, _, w⟩ | ⟨w, q⟩
    · omega
    · have := b5 w; omega
  zc
  all_goals
    uz; zs; zj q
    · uz; zs
      refine .jmp (compare16 x hw hc L (maxLen W.sn p + 1) K ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ hd1 (by dsimp only; omega) hc' ?_ rfl ?_ ?_ ?_ ?_)
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · intro j hj; exact absurd hj (Nat.not_lt_zero _)
      · intro w
        rcases tail with ⟨_, w1, w2⟩ | ⟨w1, _⟩
        · rw [w1, w2, Nat.mod_eq_of_lt (le_lt W.m _ 4)] at q; try rw [Nat.mod_eq_of_lt (le_lt W.m _ 4)] at q
          exact le_eq q
        · exact absurd w w1
    · exact .jmp (reject16 x hw L K ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨b1, b2, b3, b4, b5, b6⟩, lt, mx, t, rp, tail⟩ hd1 (by dsimp only; omega) hc')

theorem add16 (x : Ctx W src) (hw : W.w = 2) {s k a S} (L : SrchK W src (code16 arch) s.bx) (i : Srch W src s k a) (t : Tabs.Ok ⟨s.t, s.u⟩ S s.bx)
    (h8 : AddT arch W s) (hd : s.di < 65536) (hc : s.cx = s.t s.di) (hs : s.si = le W.m (W.slo + s.bx) 4) : Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_add) s := by
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, h, b2⟩ := i
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := x.d1; have := x.d2
  have ft := x.fit; rw [hw] at ft
  have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hd (by rw [hw]; omega)
  rw [show s.bx % 65536 = s.bx by omega, ← hc] at t'
  have v := t.hash _ hd; dsimp only at v; rw [← hc] at v
  zc
  all_goals
    uz; zs; zj q
    · exact miss (.inl rfl) x L ⟨ax, dx, hash, sn, depth, sm⟩ ⟨anc, ptr, ml⟩ hk rfl h b2 t'
    have v := v.resolve_left q
    have v2 := t.lt _ v
    zs
    refine .jmp (walk16 x hw L W.depth.succ (by omega) _ 0 ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, ⟨rfl, b2, rfl, Nat.zero_le _, fun z => absurd rfl z, fun z => absurd rfl z⟩,
      ?_, ?_, t', ?_, .inl ⟨rfl, hs, ax⟩⟩ ⟨.inl v, ?_, ?_, ?_⟩ ?_ ?_) <;> (try dsimp only) <;> try omega
    · unfold maxLen; omega
    · rw [and8 (by omega), maxLen, sn]

theorem search16 (x : Ctx W src) (hw : W.w = 2) (n : Nat) : ∀ s k a S, Srch W src s k a → Tabs.Ok ⟨s.t, s.u⟩ S s.bx → W.sn < s.bx + n → Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_search) s := by
  induction n with
  | zero => intro s k a S i _ h; have := i.sn; omega
  | succ n ih =>
  intro s k a S i t hn
  have L : SrchK W src (code16 arch) s.bx := fun s' k' a' S' i' t' h' => ih s' k' a' S' i' t' (by omega)
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, h, b2⟩ := i
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'
  zc
  all_goals
    uz; zs
    generalize hh : shr32 _ _ = v
    have hv : v < 65536 := hh ▸ shr32_lt _
    zs; zj q
    · exact add16 x hw L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, b2⟩ t (by first | exact hash | trivial) hv rfl (by dsimp only; rw [ax])
    zs; zj q'
    · uz; zs; zj q2
      · exact add16 x hw L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, b2⟩ t (by first | exact hash | trivial) hv rfl (by dsimp only; rw [ax])
      · refine .jmp (end_ (.inl rfl) x ⟨anc, ptr, ml⟩ (by omega) h (by dsimp only; omega) (.inr (.inr ⟨hk, q2⟩)) fun _ => ⟨S, ?_⟩)
        rw [lim, rd_length, ite_eq_right (by omega)]; exact t
    · exact .jmp (add16 x hw L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, h, b2⟩ t (by first | exact hash | trivial) hv rfl (by dsimp only; rw [ax]))

/-- **`hcNext16` on the small machine.** -/
theorem hcNext16_ok (hw : W.w = 2) {s} (p : Pre W src s) : Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_entry) s := by
  have ⟨x, ⟨S, t⟩, mem⟩ := p
  have := x.sn'; have := x.len; have := x.si; have := x.st; have := x.an
  zc
  all_goals
    uz; zs; zj q
    · refine end_ (.inl rfl) x (k := 0) (a := W.anc) ⟨rfl, rfl, .nil⟩ (by omega) ⟨x.an, Nat.le_refl _, fun z => absurd rfl z⟩ ?_ (.inl ?_) (fun z => ?_) <;> dsimp only at * <;> omega
    · zs
      by_cases w : W.from_ = W.si
      · -- nothing to add
        refine .jmp ?_; uz; zs; zj q'
        · exact search16 x hw (W.sn + 1) _ 0 W.anc S ⟨⟨rfl, rfl, rfl, rfl, rfl, sm⟩, ⟨rfl, rfl, .nil⟩, by omega, ⟨x.an, Nat.le_refl _, fun z => absurd rfl z⟩, by dsimp only; omega⟩ (t.mono x.st) (by dsimp only; omega)
        · omega
      · refine .jmp (index (.inl ⟨rfl, hw⟩) x (k := 0) (a := W.anc) (S := S) (p := W.from_) (fun s' k' a' S' i' t' _ => search16 x hw (W.sn + 1) s' k' a' S' i' t' (by omega))
          ⟨⟨rfl, rfl, rfl, rfl, rfl, sm⟩, ⟨rfl, rfl, .nil⟩, by omega, ⟨x.an, Nat.le_refl _, fun z => absurd rfl z⟩, ?_⟩ ?_ t x.st) <;> dsimp only <;> omega
#print axioms hcNext16_ok
end Lz4.HC
