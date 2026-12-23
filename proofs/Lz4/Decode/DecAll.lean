import Lz4.Decode.DecLit
/-! All of lz4's decodeBlock does what `Lz4.Block.decode` says. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length sequence sequences decode)
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop}

theorem shr4 {t : Nat} : t / 2 ^ 4 = t / 16 := rfl

/-- The short path's copy of a match: 8, 8 and 2 bytes, from at least 8 back. -/
theorem short_copy {m : Nat → Byte} {D off : Nat} (h8 : 8 ≤ off) (h : off ≤ D) :
    Agree m D off (put (put (put m D 8 (byteOf (le m (D - off) 8))) (D + 8) 8
      (byteOf (le (put m D 8 (byteOf (le m (D - off) 8))) (D - off + 8) 8))) (D + 16) 2
      (byteOf (le (put (put m D 8 (byteOf (le m (D - off) 8))) (D + 8) 8
        (byteOf (le (put m D 8 (byteOf (le m (D - off) 8))) (D - off + 8) 8))) (D - off + 16) 2))) (D + 18) := by
  have o0 : 0 < off := by omega
  have step : ∀ (m' : Nat → Byte) (p w : Nat), Agree m D off m' (D + p) → w ≤ off →
      Agree m D off (put m' (D + p) w (byteOf (le m' (D - off + p) w))) (D + (p + w)) := by
    intro m' p w hA hw
    bytes Mul.one
  have hA : Agree m D off m (D + 0) := by
    intro i hi; unfold spec; rw [dite_eq_right (by omega)]
  have a1 := step _ 0 8 hA h8
  have a2 := step _ 8 8 a1 h8
  exact step _ 16 2 a2 (by omega)

set_option maxHeartbeats 1000000 in
/-- One sequence, from `loop`. -/
theorem loop_ (k : Cont arch W M dict N P) {s : St} {out r} {t : Byte} (h : Dyn W M out s) (hs : Src W M s.si (t :: r))
    (hr : r.length < N) : At arch W (P (sequence dict (W.hi - W.lo) (t :: r) out)) .L_loop s := by
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  have ⟨b1, b2, b3, b4, b5, b6, b7, apS, apK⟩ := k.bufs
  have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl
  have ht : s.m s.si = t := (h.src k.bufs hlo (by omega)).trans hs.head
  have tl := t.isLt
  rw [sequence_eq]
  obtain ⟨g1, hg1⟩ : ∃ z, z = arch := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ z, z = arch := ⟨_, rfl⟩
  cases arch <;> (
  uz; z1; rw [le1, ht]; zs; zj h1
  · -- The literal length goes on after the token.
    have e : t.toNat / 16 = 15 := by omega
    have e' : length (t.toNat / 16) r = (lengthExt r).map fun (n, rest) => (15 + n, rest) := by
      unfold length; rw [ite_eq_left e]
    rw [e', Option.bind_map]
    uz; zs
    refine .jmp ?_
    rw [shr4, e]
    exact litExtLoop (P := P) (s := { s with di := t.toNat }) k.bufs k.none_
      (fun n r => afterLit dict (W.hi - W.lo) (t.toNat % 16) n r out)
      144115188075855871 r.length (by omega) (dy h)
      (fun n r' a b z c l hs' hr' hn' => literalsChecked k (dy h) hs' (by omega) rfl rfl (by omega))
      r 15 (s.si + 1) s.r12 _ _ _ hs.tail (Nat.le_refl _) (by omega)
  have e' : length (t.toNat / 16) r = some (t.toNat / 16, r) := by unfold length; rw [ite_eq_right (by omega)]
  rw [e', Option.bind_some]
  dsimp only
  have lits : ∀ z c l, At g1 W (P (afterLit dict (W.hi - W.lo) (t.toNat % 16) (t.toNat / 16) r out)) .L_literals
      ({ s with di := t.toNat, r14 := t.toNat / 16, zf := z, cf := c, lt := l }) := by
    intro z c l
    subst hg1; uz; zs
    exact .jmp (literalsChecked k (dy h) hs.tail hr rfl rfl (by omega))
  subst hg1; zs; zj h2
  · exact lits _ _ _
  zs; zj h3
  · exact lits _ _ _
  -- The short path: 16 bytes at once, of which `c` are literals.
  generalize hc : t.toNat / 16 = c at *
  have hc14 : c ≤ 14 := by omega
  have hrl : 16 < r.length := by omega
  rw [afterLit, ite_eq_right (by omega)]
  obtain ⟨lo, hi', r', er⟩ : ∃ lo hi' r', r.drop c = lo :: hi' :: r' := by
    match h : r.drop c, (by simp only [List.length_drop]; omega : 2 ≤ (r.drop c).length) with
    | lo :: hi' :: r', _ => exact ⟨lo, hi', r', rfl⟩
  have hs2 : Src W M (s.si + 1 + c) (lo :: hi' :: r') := er ▸ hs.tail.drop c (by omega)
  have rl : r'.length + 2 + c = r.length := by
    have := congrArg List.length er; simp only [List.length_drop, List.length_cons] at this; omega
  rw [er]
  show Runs _ _ (P (afterOff dict (W.hi - W.lo) (t.toNat % 16) (lo.toNat + 256 * hi'.toNat) r' (out ++ r.take c))) _ _
  have ax1 : s.ax + 32 < W.hi := by omega
  z1; z1
  -- The memory after the literals.
  have hd : ∀ u : St, u.cx = s.cx → u.dx = s.dx → u.bx = s.bx → u.r8 = s.r8 → u.r9 = s.r9 → u.ax = s.ax + c →
      u.m = put s.m s.ax 16 (fun j => s.m (s.si + 1 + j)) →
      Dyn W M (out ++ r.take c) u := by
    intro u ucx udx ubx ur8 ur9 uax um
    refine h.app (c := c) (by simp; omega) (by omega) ucx udx ubx ur8 ur9 uax ?_ ?_ ?_ ?_
    · intro i hi; rw [getD_app, ite_eq_left hi]
    · intro i h1 h2; rw [um]; dsimp only [put]; rw [ite_eq_right (by omega)]
    · intro i hi
      rw [um, getD_app, ite_eq_right (by omega), Nat.add_sub_cancel_left, hs.tail.take hi (by omega)]
      dsimp only [put]; rw [ite_eq_left (by omega), ← h.src k.bufs (by omega) (by omega)]
      congr 1; omega
    · intro i hi; rw [um]; dsimp only [put]; rw [ite_eq_right (by omega)]
  revert hd
  generalize (put s.m s.ax 16 fun j => s.m (s.si + 1 + j)) = m1
  intro hd
  have hD := hd { s with ax := s.ax + c, m := m1 } rfl rfl rfl rfl rfl rfl rfl
  have e0 : m1 (s.si + 1 + c) = lo := (hD.src k.bufs (by omega) (by omega)).trans hs2.head
  have e1 : m1 (s.si + 1 + c + 1) = hi' := (hD.src k.bufs (by omega) (by omega)).trans hs2.tail.head
  have l0 := lo.isLt; have l1 := hi'.isLt
  z1; z1
  rw [le2, show s.si + c + 1 = s.si + 1 + c by omega, e0, e1]
  generalize ho : lo.toNat + 256 * hi'.toNat = off
  zs; rw [and15]
  have hs3 : Src W M (s.si + c + 3) r' := by
    have := hs2.tail.tail; rwa [show s.si + 1 + c + 1 + 1 = s.si + c + 3 by omega] at this
  have ml : ∀ z q l r11, At g2 W (P (afterOff dict (W.hi - W.lo) (t.toNat % 16) off r' (out ++ r.take c))) .L_matchLen
      ({ s with di := t.toNat, r14 := t.toNat % 16, zf := z, cf := q, lt := l, r11 := r11, r10 := off, ax := s.ax + c,
                        si := s.si + c + 3, m := m1, x0 := fun j => s.m (s.si + 1 + j) }) := by
    intro z q l r11
    subst hg2; exact matchLen k (hd _ rfl rfl rfl rfl rfl rfl rfl) hs3 (by omega) rfl (by omega) rfl (by omega)
  subst hg2; zj h4
  · exact ml _ _ _ _
  zs; zj h5
  · exact ml _ _ _ _
  zs; zj h6
  · exact ml _ _ _ _
  zs; zj h7
  · exact ml _ _ _ _
  have e2 : length (t.toNat % 16) r' = some (t.toNat % 16, r') := by unfold length; rw [ite_eq_right (by omega)]
  have ol : (out ++ r.take c).length = out.length + c := by simp; omega
  rw [afterOff, e2, Option.bind_some]; dsimp only; rw [afterLen, ite_eq_right (by omega)]
  zs
  refine .jmp (k.loop _ _ _ ?_ (by omega) (hD.matched (n := t.toNat % 16 + 4) (off := off) (by omega) (by omega) (by omega)
    rfl rfl rfl rfl rfl (by dsimp only; omega) ?_ ?_) hs3)
  · intro e; subst e; simp only [List.length_nil] at rl; omega
  · intro i hi
    exact short_copy (m := m1) (D := s.ax + c) (off := off) (by omega) (by omega) i (by dsimp only at hi; omega)
  · intro a ha; dsimp only [put]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])

/-- All sequences, from `loop`. -/
theorem loops (B : Bufs W) (hk : W.klo + dict.length = W.khi) (hd : ∀ i, i < dict.length → M (W.klo + i) = dict.getD i 0) (n : Nat) :
    ∀ r out (s : St), r ≠ [] → r.length ≤ n → Dyn W M out s → Src W M s.si r →
      At arch W (Post W M (sequences dict (W.hi - W.lo) n r out)) .L_loop s := by
  induction n with
  | zero => intro r out s h1 h2; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h1
  | succ n ih =>
    have fin : ∀ out (s : St), Dyn W M out s →
        At arch W (Post W M (sequences dict (W.hi - W.lo) n [] out)) .L_done s := by
      intro out s h
      rw [show sequences dict (W.hi - W.lo) n [] out = some out by cases n <;> rfl]
      exact done B h
    have k : Cont arch W M dict (n + 1) (fun o => Post W M (o.bind fun (r, out) => sequences dict (W.hi - W.lo) n r out)) :=
      { bufs := B, none_ := rfl, dlen := hk, dict := hd
        loop := fun r out s h1 h2 h3 h4 => ih r out s h1 (by omega) h3 h4
        done := fin
        next := fun r out s h2 h3 h4 => by
          have hl := h4.len
          have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h3
          have := B.shi
          cases arch <;> (
          uz; zs; zj h1
          · exact ih r out _ (by intro e; subst e; simp only [List.length_nil] at hl; omega) (by omega) (dy h3) h4
          · have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; exact .jmp (fin _ _ (dy h3))) }
    intro r out s h1 h2 h3 h4
    match r, h1, h2, h4 with
    | t :: r, _, h2, h4 => simp only [List.length_cons] at h2; exact loop_ k h3 h4 (by omega)

/-- `decodeBlock` stops, reads and writes only where it may, and returns and leaves what the spec says. -/
theorem decodeBlock_ok (B : Bufs W) {src dict : List Byte} (s : St) (hs : Src W s.m W.slo src)
    (hk : W.klo + dict.length = W.khi) (hd : ∀ i, i < dict.length → s.m (W.klo + i) = dict.getD i 0) :
    At arch W (Post W s.m (decode dict (W.hi - W.lo) src)) .L_entry s := by
  have ⟨b1, b2, b3, b4, b5, b6, b7, apS, apK⟩ := B
  have hl := hs.len
  obtain ⟨z, hz⟩ : ∃ z, z = arch := ⟨_, rfl⟩
  cases arch <;> (
  uz; zs; zj h1
  · have : src = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact corrupt fun _ _ => rfl
  have hne : src ≠ [] := by intro e; subst e; simp only [List.length_nil] at hl; omega
  rw [decode, ite_eq_right hne]
  have go : ∀ t : St, t.cx = W.lo → t.dx = W.hi → t.r8 = W.shi → (t.bx = 0 ∨ t.bx + 32 = W.hi) →
      t.ax = W.lo → t.si = W.slo → t.m = s.m →
      At z W (Post W s.m (sequences dict (W.hi - W.lo) src.length src [])) .L_dstShort t := by
    intro t cx dx r8 bx ax si m
    have fin : ∀ u : St, u.cx = t.cx → u.dx = t.dx → u.r8 = t.r8 → u.bx = t.bx → u.ax = t.ax →
        u.si = t.si → u.m = t.m → (u.r9 = 0 ∨ u.r9 + 17 = W.shi) →
        At z W (Post W s.m (sequences dict (W.hi - W.lo) src.length src [])) .L_srcShort u := by
      intro u ucx udx ur8 ubx uax usi um ur9
      subst hz; uz
      refine .jmp (loops B hk hd _ src [] u hne (Nat.le_refl _) ⟨by omega, by omega, by omega, by omega, ur9, by simp; omega, by omega, ?_, ?_⟩ ?_)
      · intro a _; rw [um, m]
      · intro i hi; simp at hi
      · rw [usi, si]; exact hs
    subst hz; uz; zs; zj h2
    · exact fin _ rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    · zs; exact .jmp (fin _ rfl rfl rfl rfl rfl rfl rfl (.inr (by dsimp only; omega)))
  subst hz; zs; zj h2
  · exact go _ rfl (by dsimp only; omega) (by dsimp only; omega) (.inl rfl) rfl rfl rfl
  · zs; exact .jmp (go _ rfl (by dsimp only; omega) (by dsimp only; omega) (.inr (by dsimp only; omega)) rfl rfl rfl))

/-- The assumptions can be met: 6 bytes of `src`, 5 of `dict` and 8 of `dst`. -/
example : Bufs ⟨4096, 4104, 8192, 8198, 4104, 4109, true, true⟩ := by
  constructor <;> dsimp only <;> omega
#print axioms decodeBlock_ok
end Lz4.Decode.Dec
