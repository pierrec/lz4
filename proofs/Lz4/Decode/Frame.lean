import Lz4.Decode.Match
/-! What the match copy leaves alone, and that its assumptions can be met. -/
namespace Lz4.Decode
variable {W : World}

/-- The decoder's own registers, which the match copy must preserve, and memory outside dst. -/
structure Same (W : World) (s t : St) : Prop where
  cx : t.cx = s.cx
  dx : t.dx = s.dx
  bx : t.bx = s.bx
  si : t.si = s.si
  r8 : t.r8 = s.r8
  r9 : t.r9 = s.r9
  m : ∀ i, i < W.org ∨ W.hi ≤ i → t.m i = s.m i

def _root_.Lz4.N.free : N → Bool | .cx | .dx | .bx | .si | .r8 | .r9 => false | _ => true
/-- Whether a step leaves them alone. Of the steps, those that the match copy has. -/
def _root_.Lz4.Op.free {A} : Op A → Bool
  | .mov d _ | .lea d _ | .dec d | .inc d | .add d _ _ | .sub d _ _ | .subs d _ _ | .or d _ _ | .mul d _ _ | .shl d _ _ | .ld _ d _ => d.free
  | .cmp .. | .test _ | .tst .. | .feat _ | .st .. | .ldx .. | .stx .. | .ldx2 .. | .stx2 .. | .splat _ | .copy64 .. | .vzeroupper | .prefetchw => true
  | _ => false
/-- Whether it is such a step, or a jump. -/
def stays : Ln → Bool | .i x => x.free | .jcc .. | .jmp _ => true | _ => false

theorem Same.refl (s : St) : Same W s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Same.trans {s t u : St} (a : Same W s t) (b : Same W t u) : Same W s u :=
  ⟨b.cx.trans a.cx, b.dx.trans a.dx, b.bx.trans a.bx, b.si.trans a.si, b.r8.trans a.r8, b.r9.trans a.r9, fun i hi => (b.m i hi).trans (a.m i hi)⟩
theorem set_same {s d v} (f : d.free = true) : Same W s (s.set d v) := by
  cases d <;> first | exact absurd f (by decide) | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem setx_same {s d v} : Same W s (s.setx d v) := by cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem fl_same {s t z c l} (h : Same W s t) : Same W s (t.fl z c l) := ⟨h.cx, h.dx, h.bx, h.si, h.r8, h.r9, h.m⟩
theorem put_same {s a w v} (h : InD W a w) : Same W s { s with m := put s.m a w v } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by have := h.1; have := h.2; dsimp only [put]; rw [ite_eq_right (by omega)]⟩
theorem next_same {s} {i : Op Arg} (h : ok W.env s i) (f : i.free = true) : Same W s (next W.env s i) := by
  cases i <;> first
    | (cases f; done)
    | exact fl_same (Same.refl s) | exact Same.refl s | exact set_same f | exact fl_same (set_same f) | exact put_same h | exact setx_same
    | exact setx_same.trans setx_same
    | exact (put_same h.1).trans (put_same (s := { s with m := _ }) h.2)
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | (rename_i d r
       have a := put_same (W := W) (s := s) (v := fun j => s.m (s.get r + j)) h.2.1
       exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (a.trans (put_same (s := { s with m := _ }) h.2.2)).m⟩)

/-- What is so of the match copy alone is so of it in the decoder. -/
theorem copy_in {arch : Arch} {P : St → Prop} {s0 : St} {Q : St → Prop} {c s} (r : Runs (machine W.env) (copy arch) Q c s) (h0 : Same W s0 s)
    (hn : ∀ t, Q t → Same W s0 t → At arch W P .L_next t) :
    (c = copy arch .L_next → At arch W P .L_next s) ∧ (c.all stays = true → Runs (machine W.env) (code arch) P c s) := by
  -- Every block is `next`, or in the match copy, or not there.
  have all (l : Lab) : l = .L_next ∨ (copy arch l = code arch l ∧ (copy arch l).all stays = true) ∨ copy arch l = [] := by
    by_cases h : l.copies = true
    · exact .inr (.inl ⟨copy_eq h, by cases arch <;> cases l <;> first | cases h; done | decide⟩)
    · cases l <;> first | exact .inl rfl | exact .inr (.inr rfl) | exact absurd rfl h
  have at_ {l : Lab} {s : St} (h : (copy arch l = copy arch .L_next → At arch W P .L_next s) ∧ ((copy arch l).all stays = true → Runs (machine W.env) (code arch) P (copy arch l) s)) :
      At arch W P l s := by
    rcases all l with rfl | ⟨a, b⟩ | a
    · exact h.1 rfl
    · have := h.2 b; rw [a] at this; exact this
    · rw [a] at h; exact nomatch h.2 rfl
  have nx {x : Ln} {c : List Ln} (h : stays x = true) (e : x :: c = copy arch .L_next) : False := by cases e; cases h
  have two {x : Ln} {c : List Ln} (h : (x :: c).all stays = true) : stays x = true ∧ c.all stays = true := by simpa using h
  induction r with
  | ret q => exact ⟨fun _ => hn _ q h0, fun a => by cases (two a).1⟩
  | i e _ ih =>
    refine ⟨fun e => (by cases e), fun a => ?_⟩
    have ⟨a, b⟩ := two a
    simp only [machine] at e; split at e
    · next o => cases e; exact .i (by simp only [machine, o, ite_true]) ((ih (h0.trans (next_same o a))).2 b)
    · cases e
  | jmp _ ih => exact ⟨fun e => (nx rfl e).elim, fun _ => .jmp (at_ (ih h0))⟩
  | taken o _ ih => exact ⟨fun e => (nx rfl e).elim, fun _ => .taken o (at_ (ih h0))⟩
  | not o _ ih => exact ⟨fun e => (nx rfl e).elim, fun a => .not o ((ih h0).2 (two a).2)⟩
  | call => exact ⟨fun e => (by cases e), fun a => by cases (two a).1⟩

/-- **The match copy, in the decoder**, and what it leaves alone. -/
theorem copyMatch_in {arch : Arch} {P : St → Prop} {D off n : Nat} (s : St) (cx : Cx W D off n) (hD : s.ax = D)
    (h3 : s.r11 + off = s.ax) (h1 : s.r14 = n) (h2 : s.r10 = off) (h4 : s.ax + s.r12 = W.hi)
    (hn : ∀ t : St, t.ax = D + n → (∀ i, i < D + n → t.m i = spec s.m D off i) → Same W s t → At arch W P .L_next t) : At arch W P .L_copyMatch s := by
  have r := (copy_in (P := P) (copyMatch (arch := arch) s cx hD h3 h1 h2 h4) (Same.refl s) fun t q => hn t q.1 q.2).2
  rw [copy_eq rfl] at r; exact r (by cases arch <;> decide)

/-- The assumptions are met by, for example, 100 bytes from 3 back in a 200-byte dst. -/
example : Cx ⟨4096, 4096, 4296, 0, 0, 0, 0, true, true⟩ 4106 3 100 := by constructor <;> decide

/-- The spec says what a match says: "ab", then 5 bytes from 2 back, is "abababa". -/
example : (List.range 7).map (spec (fun i => if i = 0 then 97 else if i = 1 then 98 else 0) 2 2)
    = [97, 98, 97, 98, 97, 98, 97] := by
  simp [List.range, List.range.loop, spec]

end Lz4.Decode
