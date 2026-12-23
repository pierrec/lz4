import Lz4.HC.Lemmas
/-! `hcNext16` and `hcNext32`: what the two have in common, and then each. -/
namespace Lz4.HC
open Lz4.Fast (low xor64 upd low_spec le_eq xor_ne)
open Lz4.Hc (Match Matches Tabs lim maxLen)

variable {W : World} {src : List Byte} {arch : Arch} {C : Lab → List Ln}

theorem end_ (hC : C = code16 arch ∨ C = code32 arch) (c : Ctx W src) {s k a} (g : Got W src s k a) (hk : k ≤ 64) (p : At W k a s.bx) (h0 : s.bx ≤ 2 * src.length)
    (h1 : W.sn ≤ s.bx ∨ (k = 64 ∧ s.bx = a) ∨ (k < 64 ∧ s.bx ≠ W.runAt))
    (h2 : s.bx < W.sn → ∃ S, Tabs.Ok ⟨s.t, s.u⟩ S (lim (rd s.q k) s.bx)) : Runs (machine W.env) C (Post W src) (C .L_end) s := by
  have ⟨anc, ptr, ml⟩ := g
  have := c.shq
  rcases hC with rfl | rfl <;> zc <;> (uz; zs; exact .ret ⟨k, a, by dsimp only; omega, hk, ml, p, h0, h1, h2⟩)
/-- Going on with the search is right, from any later position. -/
abbrev SrchK (W : World) (src : List Byte) (C : Lab → List Ln) (p : Nat) : Prop :=
  ∀ s k a S, Srch W src s k a → Tabs.Ok ⟨s.t, s.u⟩ S s.bx → p < s.bx → Runs (machine W.env) C (Post W src) (C .L_search) s

theorem miss (hC : C = code16 arch ∨ C = code32 arch) (c : Ctx W src) {s k a S p} (L : SrchK W src C p) (f : Fix W s) (g : Got W src s k a) (hk : k < 64)
    (hp : s.pos = p) (h : At W k a p) (hs : p < W.sn) (t : Tabs.Ok ⟨s.t, s.u⟩ S (p + 1)) : Runs (machine W.env) C (Post W src) (C .L_miss) s := by
  have ⟨ax, dx, hash, sn, depth, mem⟩ := f
  have ⟨anc, ptr, ml⟩ := g
  have ⟨h1, h2, h3⟩ := h
  have := c.sn'; have := c.len
  rcases hC with rfl | rfl <;> zc
  all_goals
    uz; zs; zj q
    · refine L _ k a S ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, ⟨?_, ?_, fun z => ?_⟩, ?_⟩ (t.mono ?_) ?_ <;> dsimp only <;> try omega
    · refine .jmp (end_ (by first | exact .inl rfl | exact .inr rfl) c (k := k) (a := a) ⟨anc, ptr, ml⟩ (by omega) ⟨?_, ?_, fun z => ?_⟩ ?_ (.inl ?_) (fun z => ?_)) <;> dsimp only at * <;> try omega

/-! ### Adding positions -/
theorem insert16 (c : Ctx W src) (hw : W.w = 2) (n : Nat) : ∀ {s k a S p}, SrchK W src (code16 arch) p → Srch W src s k a → p < s.bx → Tabs.Ok ⟨s.t, s.u⟩ S (ins arch s) → ins arch s + (n + 1) = s.bx →
    InsT arch W s → Runs (machine W.env) (code16 arch) (Post W src) (code16 arch .L_insert) s := by
  have f' := c.fit; rw [hw] at f'
  induction n with
  | zero =>
    intro s k a S p L h hp t hn hc
    have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ := h
    have := c.sn'; have := c.shi; have := c.shi'; have := c.len
    have e : ins arch s % 65536 = ins arch s := by omega
    zc
    all_goals
      uz; zs
      generalize hh : shr32 _ _ = v
      have hv : v < 65536 := hh ▸ shr32_lt _
      zs; zj q
      · omega
      · have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hv (by rw [hw]; omega)
        rw [e, hn] at t'
        exact .jmp (L _ k a _ ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ t' hp)
  | succ n ih =>
    intro s k a S p L h hp t hn hc
    have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ := h
    have := c.sn'; have := c.shi; have := c.shi'; have := c.len
    have e : ins arch s % 65536 = ins arch s := by omega
    zc
    all_goals
      uz; zs
      generalize hh : shr32 _ _ = v
      have hv : v < 65536 := hh ▸ shr32_lt _
      zs; zj q
      · have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hv (by rw [hw]; omega)
        rw [e] at t'
        exact ih L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ hp t' (by dsimp only; omega) hc
      · omega
theorem insert32 (c : Ctx W src) (hw : W.w = 4) (n : Nat) : ∀ {s k a S p}, SrchK W src (code32 arch) p → Srch W src s k a → p < s.bx → Tabs.Ok ⟨s.t, s.u⟩ S (ins arch s) → ins arch s + (n + 1) = s.bx →
    InsT arch W s → Runs (machine W.env) (code32 arch) (Post W src) (code32 arch .L_insert) s := by
  induction n with
  | zero =>
    intro s k a S p L h hp t hn hc
    have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ := h
    have := c.sn'; have := c.shi; have := c.shi'; have := c.len
    zc
    all_goals
      uz; zs
      generalize hh : shr32 _ _ = v
      have hv : v < 65536 := hh ▸ shr32_lt _
      zs; zj q
      · omega
      · have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hv (by rw [hw]; omega)
        rw [hn] at t'
        exact .jmp (L _ k a _ ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ t' hp)
  | succ n ih =>
    intro s k a S p L h hp t hn hc
    have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ := h
    have := c.sn'; have := c.shi; have := c.shi'; have := c.len
    zc
    all_goals
      uz; zs
      generalize hh : shr32 _ _ = v
      have hv : v < 65536 := hh ▸ shr32_lt _
      zs; zj q
      · have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hv (by rw [hw]; omega)
        exact ih L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs⟩ hp t' (by dsimp only; omega) hc
      · omega
/-- The size of an entry goes with the code. -/
def Is (arch : Arch) (W : World) (C : Lab → List Ln) : Prop := (C = code16 arch ∧ W.w = 2) ∨ (C = code32 arch ∧ W.w = 4)
theorem Is.c (h : Is arch W C) : C = code16 arch ∨ C = code32 arch := h.imp And.left And.left
theorem index (hC : Is arch W C) (c : Ctx W src) {s k a S p} (L : SrchK W src C p) (h : Srch W src s k a) (hp : p < s.bx) (t : Tabs.Ok ⟨s.t, s.u⟩ S (ins arch s)) (hs : ins arch s ≤ s.bx) :
    Runs (machine W.env) C (Post W src) (C .L_index) s := by
  have ⟨⟨ax, dx, hash, sn, depth, mem⟩, ⟨anc, ptr, ml⟩, hk, pp, hs'⟩ := h
  have := c.sn'; have := c.len
  obtain ⟨n, hn⟩ : ∃ n, ins arch s < s.bx → ins arch s + (n + 1) = s.bx := ⟨s.bx - ins arch s - 1, by omega⟩
  rcases hC with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · zc
    all_goals
      uz; zs; zj q
      · exact L _ k a S ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs'⟩ (t.mono hs) hp
      · zs; exact .jmp (insert16 c hw n L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs'⟩ hp t (by dsimp only [ins]; exact hn (by omega)) (by first | exact hash | trivial))
  · zc
    all_goals
      uz; zs; zj q
      · exact L _ k a S ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs'⟩ (t.mono hs) hp
      · zs; exact .jmp (insert32 c hw n L ⟨⟨ax, dx, hash, sn, depth, sm⟩, ⟨anc, ptr, ml⟩, hk, pp, hs'⟩ hp t (by dsimp only [ins]; exact hn (by omega)) (by first | exact hash | trivial))

/-! ### A match -/
theorem fin (hC : Is arch W C) (c : Ctx W src) {s k a S p n} (L : SrchK W src C p) (f : Fix W s) (g : Got W src s k a) (hk : k < 64) (h : At W k a p)
    (b : Best W src s p n) (hn : n ≠ 0) (t : Tabs.Ok ⟨s.t, s.u⟩ S (p + 1)) : Runs (machine W.env) C (Post W src) (C .L_found) s := by
  have ⟨ax, dx, hash, sn, depth, mem⟩ := f
  have ⟨anc, ptr, ml⟩ := g
  have ⟨h1, h2, h3⟩ := h
  have ⟨b1, b2, b3, b4, b5, b6⟩ := b
  have b5 := b5 hn; have b6 := b6 hn
  have := c.sn'; have := c.len; have := c.shq
  have := b6.o2
  unfold maxLen at b4
  have ml' := snoc ml h1 b5 b6 (by omega) (by omega)
  have Q : ∀ q : Nat → Nat, q = upd (upd (upd s.q ((W.seqs + 12 * k + 0 - W.seqs) / 4) (p % 4294967296)) ((W.seqs + 12 * k + 4 - W.seqs) / 4) (n % 4294967296))
      ((W.seqs + 12 * k + 8 - W.seqs) / 4) (s.off % 4294967296) → rd q (k + 1) = rd s.q k ++ [⟨p, n, s.off⟩] := by
    intro q e; subst e
    apply rd_snoc
    · intro i hi; simp only [upd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [upd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · simp only [upd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · simp only [upd]; rw [ite_eq_left (by omega)]; omega
  have E : ∀ s' : St, rd s'.q (k + 1) = rd s.q k ++ [⟨p, n, s.off⟩] → s'.ptr = W.seqs + 12 * (k + 1) → s'.anc = p + n → s'.bx = p + n →
      s'.t = s.t → s'.u = s.u → k + 1 = 64 ∨ W.sn ≤ p + n → Runs (machine W.env) C (Post W src) (C .L_end) s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7
    refine end_ hC.c c (k := k + 1) (a := p + n) ⟨e3, e2, e1 ▸ ml'⟩ (by omega) ⟨by omega, by omega, fun _ => by omega⟩ (by omega) (by omega) fun z => ⟨S, ?_⟩
    have : k + 1 = 64 := by omega
    rw [e1, e5, e6, lim, List.length_append, rd_length, List.length_cons, List.length_nil, ite_eq_left (by omega), List.getLast?_concat]
    exact t
  have I : ∀ s' : St, Fix W s' → rd s'.q (k + 1) = rd s.q k ++ [⟨p, n, s.off⟩] → s'.ptr = W.seqs + 12 * (k + 1) → s'.anc = p + n → s'.bx = p + n →
      s'.t = s.t → s'.u = s.u → p + 1 ≤ ins arch s' → ins arch s' ≤ p + n → k + 1 ≠ 64 → p + n < W.sn → Runs (machine W.env) C (Post W src) (C .L_index) s' := by
    intro s' f' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    refine index hC c (k := k + 1) (a := p + n) (S := S) L ⟨f', ⟨e3, e2, e1 ▸ ml'⟩, by omega, ⟨by omega, by omega, fun _ => by omega⟩, by omega⟩ (by omega) ?_ (by omega)
    rw [e5, e6]; exact t.mono e7
  rcases hC with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · zc
    all_goals
      uz; zs; rw [ptr, b1, b3]; zj q
      · refine E _ (Q _ rfl) ?_ ?_ ?_ rfl rfl ?_ <;> (try dsimp only) <;> omega
      zs; zj q'
      · refine I _ ⟨ax, dx, hash, sn, depth, sm⟩ (Q _ rfl) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> omega
      · refine .jmp (E _ (Q _ rfl) ?_ ?_ ?_ rfl rfl ?_) <;> (try dsimp only) <;> omega
  · zc
    all_goals
      uz; zs; rw [ptr, b1, b3]; zj q
      · refine E _ (Q _ rfl) ?_ ?_ ?_ rfl rfl ?_ <;> (try dsimp only) <;> omega
      zs; zj q'
      · refine I _ ⟨ax, dx, hash, sn, depth, sm⟩ (Q _ rfl) ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> first
          | omega
          | (rw [sub_less (by omega) (by omega) (by omega)]; split
             · next w => simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at w; omega
             · omega)
      · refine .jmp (E _ (Q _ rfl) ?_ ?_ ?_ rfl rfl ?_) <;> (try dsimp only) <;> omega
end Lz4.HC
