import Lz4.HC.Compare
/-! `hcNext16` and `hcNext32`: the whole of them. -/
namespace Lz4.HC
open Lz4.Fast (upd le_eq)
open Lz4.Hc (Match Matches Tabs Found hashAt)

variable {W : World} {src : List Byte} {arch : Arch} {C : Lab → List Ln}

/-- What comes after a candidate in its chain. -/
theorem next_cd {was : Prop} {src : List Byte} {t u S p c} (o : In was src ⟨t, u⟩ S (p + 1)) (h : Cd S p c) : u (c % 65536) = 0 ∨ (S (u (c % 65536)) ∧ u (c % 65536) < p) :=
  (o.ok.chain c h.s (by have := h.win; omega)).imp id fun q => ⟨q.1, Nat.lt_trans q.2 h.lt⟩

theorem walk (hC : Is arch W C) (x : Ctx arch C W src) {S p} (L : SrchK arch W src C p) (m : Nat) (hm : m ≤ 9223372036854775808) : WalkK W src C S p m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro s i cur cd hd hd1
  have K : RejK W src C S p s.r8 := reject hC x L (ih _ hd (by omega))
  have hC' := hC
  have nx := next_cd i.t cd
  have ax := i.f.ax; have cx := i.f.cx; have r10 := i.r10; have si := i.si
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := i.h.lt; have ⟨_, c1, c2, c3⟩ := cd; have := i.le; have := x.lo; have := i.h.ge; have := x.l3; have := i.ge
  have ft := x.fit
  have ta : tailAt W p s.best + (p - W.low) + 3 = s.best ∨ tailAt W p s.best = 0 := by dsimp only [tailAt]; omega
  generalize he : tailAt W p s.best = e at *
  zc hC <;> rw [hw] at ft
  all_goals
    uz; zs; zj q
    · have q2 : Lz4.le s.m (W.slo + p + e) 4 = Lz4.le s.m (W.slo + s.bx + e) 4 := by
        rw [si, Nat.mod_eq_of_lt (le_lt s.m _ 4)] at q
        exact q.trans (congrArg (fun a => Lz4.le s.m a 4) (by omega))
      refine compare hC' x K ⟨⟨i.of rfl, hd1, by dsimp only; omega, ?_⟩, cd, fun j hj => ?_⟩ cur rfl
      · dsimp only; first | exact nx | (rw [Nat.mod_eq_of_lt (by omega)] at nx; exact nx)
      · dsimp only; rw [he]; exact le_eq q2 j hj
    · refine .jmp (K _ ⟨i.of rfl, hd1, by dsimp only; omega, ?_⟩ cur rfl)
      dsimp only; first | exact nx | (rw [Nat.mod_eq_of_lt (by omega)] at nx; exact nx)

/-! ### The search from a position -/
set_option maxHeartbeats 1000000 in
theorem search (hC : Is arch W C) (x : Ctx arch C W src) (n : Nat) : ∀ s S, Srch arch W src s S → W.sn < posn arch s + n → Runs (machine W.env) C (Post W src) (C .L_search) s := by
  induction n with
  | zero => intro s S i h; have := i.h.lt; omega
  | succ n ih =>
  intro s S i hn
  have L : SrchK arch W src C (posn arch s) := fun s' S' i' h' => ih s' S' i' (by omega)
  have hC' := hC
  have ⟨⟨ax, cx, anc, ptr, lq, mem⟩, h, t, hb, ho⟩ := i
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := x.lo; have := x.l3; have := x.l5; have := x.d1; have := x.d2; have := h.ge; have := h.lt
  have ft := x.fit
  zc hC <;> rw [hw] at ft
  all_goals
    uz; zs
    generalize hh : shr32 _ _ = v
    have hv : v < 65536 := hh ▸ shr32_lt _
    first
      | have hs : hashAt src s.dx = v := by rw [hash_of mem (by omega), ← hh, lo32_le, ax]
      | have hs : hashAt src s.mb = v := by rw [hash_of mem (by omega), ← hh, lo32_le, ax]
    have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hv hs (by rw [hw]; omega)
    have v1 := t.ok.hash v hv
    dsimp only at v1
    zs
    try rw [Nat.mod_eq_of_lt (show _ < 65536 by omega)] at t'
    zj q
    · exact miss hC' x L ⟨ax, cx, anc, ptr, lq, mem⟩ h rfl t' hb ho
    have v1 := v1.resolve_left q
    have v2 := t.ok.lt _ v1
    zs
    try (have lw := low_eq (Nat.lt_trans h.lt (by omega : W.sn < 9223372036854775808))
         generalize (if less _ 65536 = true then 0 else _) = l at lw ⊢; zj q0
         · exact miss hC' x L ⟨ax, cx, anc, ptr, lq, mem⟩ h rfl t' hb ho
         zs)
    zj q1
    · refine walk hC' x L (W.depth + 1) (by omega) _ ⟨⟨ax, cx, anc, ptr, lq, mem⟩, h, rfl, t', .inl ⟨ho, hb⟩, Nat.le_of_eq hb.symm, ?_, ?_, by dsimp only; rw [anc], ?_, ?_, ?_⟩ (by dsimp only; omega) ⟨.inl v1, ?_, ?_, ?_⟩ ?_ ?_ <;>
        (try dsimp only) <;> try omega
      · rw [and8 (by omega), maxLen]
      · dsimp only [tailAt]; omega
      · exact congrArg (fun a => Lz4.le s.m a 4) (by dsimp only [tailAt]; omega)
    · zs
      refine .jmp (walk hC' x L (W.depth + 1) (by omega) _ ⟨⟨ax, cx, anc, ptr, lq, mem⟩, h, rfl, t', .inl ⟨ho, hb⟩, Nat.le_of_eq hb.symm, ?_, ?_, by dsimp only; rw [anc], ?_, ?_, ?_⟩ (by dsimp only; omega) ⟨.inl v1, ?_, ?_, ?_⟩ ?_ ?_) <;>
        (try dsimp only) <;> try omega
      · rw [and8 (by omega), maxLen]
      · dsimp only [tailAt]; omega
      · exact congrArg (fun a => Lz4.le s.m a 4) (by dsimp only [tailAt]; omega)

/-! ### Adding positions -/
theorem insert (hC : Is arch W C) (x : Ctx arch C W src) (n : Nat) : ∀ {s S}, Add arch W src s S → s.bx + (n + 1) = W.si → s.si = W.hash → s.di = 2654435761 →
    Runs (machine W.env) C (Post W src) (C .L_insert) s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s S ⟨⟨ax, cx, anc, ptr, lq, mem⟩, pos, hb, ho, t, _⟩ hn hc hd
  have hC' := hC
  have := x.sn'; have := x.len; have := x.shi; have := x.shi'; have := x.si
  have ft := x.fit
  zc hC <;> rw [hw] at ft
  all_goals
    uz; zs
    generalize hh : shr32 _ _ = v
    have hv : v < 65536 := hh ▸ shr32_lt _
    have hs : hashAt src s.bx = v := by rw [← hh, hd, ax]; exact hash_of mem (by omega)
    have t' := add_ok (M := 256 ^ W.w) t (Nat.le_refl _) hv hs (by rw [hw]; omega)
    zs
    try rw [Nat.mod_eq_of_lt (show s.bx < 65536 by omega)] at t'
    zj q
    · exact ih (n - 1) (by omega) ⟨⟨ax, cx, anc, ptr, lq, mem⟩, pos, hb, ho, t', by dsimp only; omega⟩ (by dsimp only; omega) hc hd
    · refine .jmp (search hC' x (W.sn + 1) _ (fun q => S q ∨ q = s.bx) ⟨⟨ax, cx, anc, ptr, lq, mem⟩, ⟨?_, ?_, fun _ => ?_⟩, ?_, hb, ho⟩ ?_) <;> dsimp only [posn]
      · omega
      · omega
      · omega
      · exact t'.mono (by omega)
      · omega
theorem add (hC : Is arch W C) (x : Ctx arch C W src) {s S} (a : Add arch W src s S) : Runs (machine W.env) C (Post W src) (C .L_add) s := by
  have hC' := hC
  have ⟨⟨ax, cx, anc, ptr, lq, mem⟩, pos, hb, ho, t, lt⟩ := a
  zc hC
  all_goals
    uz; zs
    exact .jmp (insert hC' x (W.si - s.bx - 1) (S := S) ⟨⟨ax, cx, anc, ptr, lq, mem⟩, pos, hb, ho, t, lt⟩ (by dsimp only; omega) rfl rfl)

/-- For the last match first, as there is less of `src` after each. -/
theorem ctx (n : Nat) : ∀ {W : World}, Is arch W C → Lim W src → W.sn < W.si + n → Ctx arch C W src := by
  induction n with
  | zero => intro W _ x h; have := x.si; omega
  | succ n ih =>
    intro W hC x h
    refine ⟨x, fun e q s S he L a => ?_⟩
    have hC' : Is arch (W.after e q) C := hC
    exact add hC' (ih hC' L (by dsimp only; omega)) a

/-- **Both on the small machine.** -/
theorem hcNext_ok (hC : Is arch W C) {s} (p : Pre W src s) : Runs (machine W.env) C (Post W src) (C .L_entry) s := by
  have ⟨c, e1, e2, e3, e4, st, ⟨S, t⟩, mem⟩ := p
  have x : Ctx arch C W src := ctx (W.sn + 1) hC c (by omega)
  have hC' := hC
  have := x.sn'; have := x.len; have := x.si
  zc hC
  all_goals
    uz; zs; zj q
    · refine search hC' x (W.sn + 1) _ S ⟨⟨rfl, rfl, e2.symm, ?_, fun i h => absurd h ?_, mem⟩, ⟨?_, ?_, fun _ => ?_⟩, t.mono ?_, e3.symm, rfl⟩ ?_ <;> (try dsimp only [posn]) <;> omega
    · refine .jmp (add hC' x (S := S) ⟨⟨rfl, rfl, e2.symm, ?_, fun i h => absurd h ?_, mem⟩, ?_, e3.symm, rfl, t, ?_⟩) <;> (try dsimp only [posn]) <;> omega
#print axioms hcNext_ok
end Lz4.HC
