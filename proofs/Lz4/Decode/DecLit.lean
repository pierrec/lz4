import Lz4.Decode.DecDict
/-! The literal side of a sequence, and all of one sequence. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length sequence sequences decode)
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop}

theorem and15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem afterOff_zero {cap nib src out} : afterOff dict cap nib 0 src out = none := by
  unfold afterOff; cases length nib src <;> simp [afterLen]

/-! ### From the offset on -/
theorem matchLen (k : Cont arch W M dict N P) {s : St} {out r nib off} (h : Dyn W M out s)
    (hs : Src W M s.si r) (hr : r.length < N) (h14 : s.r14 = nib) (hn : nib < 16) (h10 : s.r10 = off) (ho : off < 65536) :
    At arch W (P (afterOff dict (W.hi - W.lo) nib off r out)) .L_matchLen s := by
  have hl := hs.len; have := k.bufs.shi
  cases arch <;> (
  uz; zs; zj h1
  · have : off = 0 := by omega
    subst this; rw [afterOff_zero, k.none_]; exact corrupt h.keep
  zs; zj h2
  · have e : length nib r = some (nib, r) := by unfold length; rw [ite_eq_right (by omega)]
    rw [afterOff, e, Option.bind_some]
    exact matchCheck k (dictOk k) (dy h) hs hr h14 (by omega) h10 (by omega) ho
  · have e : length nib r = (lengthExt r).map fun (n, rest) => (15 + n, rest) := by unfold length; rw [ite_eq_left (by omega)]
    rw [afterOff, e, Option.bind_map]
    have := matchExtLoop (P := P) (s := s) k.bufs k.none_ (fun n r => afterLen dict (W.hi - W.lo) n off r out)
      144115188075855871 (r.length) (by omega) h
      (fun n r' a b z c l hs' hr' hn' => matchCheck k (dictOk k) (dy h) hs' (by omega) rfl (by omega) h10 (by omega) ho)
      r 15 s.si s.r12 (some (decide (s.r14 = 15))) (some (decide (s.r14 < 15))) (some (less s.r14 15)) hs (Nat.le_refl _) (by omega)
    rw [show s.r14 = 15 by omega] at this ⊢
    refine .jmp ?_
    have e14 : s.r14 = 15 := by omega
    simpa [Function.comp_def, ← e14] using this)

theorem match_ (k : Cont arch W M dict N P) {s : St} {out r t} (h : Dyn W M out s)
    (hs : Src W M s.si r) (hr : r.length < N) (hdi : s.di = t) :
    At arch W (P (afterMatch dict (W.hi - W.lo) (t % 16) r out)) .L_match s := by
  have hl := hs.len; have := k.bufs.shi; have hlo := hs.lo
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  cases arch <;> (
  uz; zs; rw [and15]; zj h1
  · have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact k.done _ _ (dy h)
  zs; zj h2
  · obtain ⟨b, rfl⟩ : ∃ b, r = [b] := List.length_eq_one_iff.mp (by omega)
    show Runs _ _ (P none) _ _
    rw [k.none_]; exact corrupt keep
  match r, hs, hr, hl with
  | [], _, _, hl => simp only [List.length_nil] at hl; omega
  | [_], _, _, hl => simp only [List.length_cons, List.length_nil] at hl; omega
  | lo :: hi' :: r, hs, hr, hl =>
    simp only [List.length_cons] at hl hr
    have e0 : s.m s.si = lo := (h.src k.bufs hlo (by omega)).trans hs.head
    have e1 : s.m (s.si + 1) = hi' := (h.src k.bufs (by omega) (by omega)).trans hs.tail.head
    z1; rw [le2, e0, e1]; zs
    have := lo.isLt; have := hi'.isLt
    refine .jmp (matchLen k (dy h) hs.tail.tail (by omega) (by dsimp only; omega) (by omega) rfl (by omega)))

/-! ### The literals -/
/-- After the literals: `c` of them, from `a`. What follows them in `dst` may have changed. -/
structure LQ (W : World) (s0 : St) (a c : Nat) (t : St) : Prop where
  cx : t.cx = s0.cx
  dx : t.dx = s0.dx
  bx : t.bx = s0.bx
  r8 : t.r8 = s0.r8
  r9 : t.r9 = s0.r9
  di : t.di = s0.di
  si : t.si = a + c
  ax : t.ax = s0.ax + c
  m1 : ∀ i, W.lo ≤ i → i < s0.ax → t.m i = s0.m i
  m2 : ∀ i, i < c → t.m (s0.ax + i) = s0.m (a + i)
  hk : ∀ i, ¬ (W.lo ≤ i ∧ i < W.hi) → t.m i = s0.m i

/-- `k` bytes of the copy done, and what `match` needs of the registers. -/
structure LI (s0 : St) (a k : Nat) (t : St) : Prop where
  cx : t.cx = s0.cx
  dx : t.dx = s0.dx
  bx : t.bx = s0.bx
  r8 : t.r8 = s0.r8
  r9 : t.r9 = s0.r9
  di : t.di = s0.di
  ax : t.ax = s0.ax + k
  m : Cpd s0.m t.m s0.ax a k

section
variable {Q : St → Prop} {s0 : St} {a c : Nat}
abbrev LC (arch : Arch) (W : World) (Q : St → Prop) (s0 : St) (a c : Nat) : Prop :=
  ∀ t : St, LQ W s0 a c t → At arch W Q .L_match t
theorem LI.q (A : Cp W s0.ax a c) {t} (h : LI s0 a c t) (hs : t.si = a + c) : LQ W s0 a c t := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  refine ⟨cx, dx, bx, r8, r9, di, hs, ax, ?_, ?_, ?_⟩ <;> intro i
  · intro h1 h2; rw [m, ite_eq_right (by omega)]
  · intro h1; rw [m, ite_eq_left (by omega)]; congr 1; omega
  · intro h1; rw [m, ite_eq_right (by omega)]

theorem lit0 (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} (h : LI s0 a c s) (h1 : s.si = a + c) :
    At arch W Q .L_lit0 s := by
  cases arch <;> (
  uz; exact .jmp (hq _ (h.q A h1)))

theorem lit1 (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} {k} (h : LI s0 a k s) (h1 : s.si = a + k)
    (h2 : k + s.r14 % 2 = c) : At arch W Q .L_lit1 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and1] at h3
  · have : k = c := by omega
    subst this; exact lit0 A hq ⟨cx, dx, bx, r8, r9, di, ax, m⟩ h1
  · zs; refine .jmp (lit0 A hq ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, ?_⟩ (by dsimp only; omega))
    cpd m)

theorem lit2 (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} {k} (h : LI s0 a k s) (h1 : s.si = a + k)
    (h2 : k + s.r14 % 4 = c) : At arch W Q .L_lit2 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and2] at h3
  · exact lit1 A hq (k := k) ⟨cx, dx, bx, r8, r9, di, ax, m⟩ h1 (by dsimp only; omega)
  · zs; refine .jmp (lit1 A hq (k := k + 2) ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega))
    cpd m)

theorem lit4 (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} {k} (h : LI s0 a k s) (h1 : s.si = a + k)
    (h2 : k + s.r14 % 8 = c) : At arch W Q .L_lit4 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and4] at h3
  · exact lit2 A hq (k := k) ⟨cx, dx, bx, r8, r9, di, ax, m⟩ h1 (by dsimp only; omega)
  · zs; refine .jmp (lit2 A hq (k := k + 4) ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega))
    cpd m)

theorem lit8 (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} {k} (h : LI s0 a k s) (h1 : s.si = a + k)
    (h2 : k + s.r14 = c) (h4 : s.r14 < 16) : At arch W Q .L_lit8 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and8] at h3
  · exact lit4 A hq (k := k) ⟨cx, dx, bx, r8, r9, di, ax, m⟩ h1 (by dsimp only; omega)
  · zs; refine .jmp (lit4 A hq (k := k + 8) ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega))
    cpd m)

theorem lit (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} {k} (h : LI s0 a k s) (h1 : s.si = a + k)
    (h2 : k + s.r14 = c) : At arch W Q .L_lit s := by
  generalize hj : s.r14 = j at h2
  induction j using Nat.strongRecOn generalizing s k with
  | _ j ih =>
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3
  · exact lit8 A hq (k := k) ⟨cx, dx, bx, r8, r9, di, ax, m⟩ h1 (by dsimp only; omega) h3
  · zs; refine .jmp (ih (j - 16) (by omega) (k := k + 16) ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega) (by omega))
    cpd m)

theorem litLoop (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} {k} (h : LI s0 a k s) (h1 : s.r10 = a + k)
    (h2 : s.r12 + 32 = s0.ax + c) (h3 : s.r11 + 32 = a + c) (h4 : k + 32 ≤ c) (h6 : s.si = a + c) :
    At arch W Q .L_litLoop s := by
  generalize hj : c - k = j
  induction j using Nat.strongRecOn generalizing s k with
  | _ j ih =>
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zm
  have m2 : Cpd s0.m (put (put s.m s.ax 16 fun j => s.m (s.r10 + j)) (s.ax + 16) 16
      fun j => s.m (s.r10 + 16 + j)) s0.ax a (k + 32) := by cpd m
  revert m2
  generalize (put (put s.m s.ax 16 fun j => s.m (s.r10 + j)) (s.ax + 16) 16
      fun j => s.m (s.r10 + 16 + j)) = m'
  intro m2
  zs; zj h5
  · refine ih (c - (k + 32)) (by omega) (k := k + 32) ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, m2⟩
      (by dsimp only; omega) h2 h3 (by omega) h6 rfl
  · zs; refine .jmp (hq _ (LI.q A ⟨cx, dx, bx, r8, r9, di, by dsimp only; omega, ?_⟩ h6))
    cpd m2)

theorem litCall (A : Cp W s0.ax a c) (hq : LC arch W Q s0 a c) {s : St} (h : LI s0 a 0 s) (h1 : s.si = a)
    (h2 : s.r14 = c) : At arch W Q .L_litCall s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  cases arch <;> (
  uz; zs
  refine .call ⟨rfl, by dsimp only [World.env, InD]; omega, by dsimp only [World.env, Rd, InD]; omega⟩ fun t ht => ?_
  have ⟨tm, t0, t1, t2, t3, t4, t5, t6, t7⟩ := ht
  zs
  refine .jmp (hq _ (LI.q A ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_))
  all_goals (try (simp only [t0, t1, t2, t3, t4, t5, t6, t7]; omega))
  dsimp only at tm ⊢; rw [tm]
  cpd m)
end

theorem Src.take {a r} (h : Src W M a r) {c i} (hi : i < c) (hc : c ≤ r.length) : (r.take c).getD i 0 = M (a + i) := by
  rw [h.at_ i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]

theorem Dyn.lits {out r s t a c} (h : Dyn W M out s) (hs : Src W M a r) (hc : c ≤ r.length) (hf : s.ax + c ≤ W.hi)
    (keep : ∀ i, i < c → s.m (a + i) = M (a + i)) (q : LQ W s a c t) : Dyn W M (out ++ r.take c) t := by
  refine h.app (c := c) (by simp; omega) hf q.cx q.dx q.bx q.r8 q.r9 q.ax ?_ q.m1 ?_ q.hk
  · intro i hi; rw [getD_app, ite_eq_left hi]
  · intro i hi; rw [q.m2 i hi, getD_app, ite_eq_right (by omega), Nat.add_sub_cancel_left, hs.take hi hc, keep i hi]

theorem afterLit_ok (k : Cont arch W M dict N P) {s : St} {out r t c} (h : Dyn W M out s) (hs : Src W M s.si r)
    (hr : r.length < N) (hdi : s.di = t) (hc : c ≤ r.length) (hf : s.ax + c ≤ W.hi) :
    LC arch W (P (afterLit dict (W.hi - W.lo) (t % 16) c r out)) s s.si c := by
  intro u q
  have := h.ax; have hl := hs.len; have hlo := hs.lo
  rw [afterLit, ite_eq_right (by omega)]
  refine match_ k (h.lits hs hc hf (fun i hi => h.src k.bufs (by omega) (by omega)) q) ?_ ?_ (q.di.trans hdi)
  · rw [q.si]; exact hs.drop c hc
  · simp only [List.length_drop]; omega

theorem literalsLong (k : Cont arch W M dict N P) {s : St} {out r t c} (h : Dyn W M out s) (hs : Src W M s.si r)
    (hr : r.length < N) (hdi : s.di = t) (h14 : s.r14 = c) :
    At arch W (P (afterLit dict (W.hi - W.lo) (t % 16) c r out)) .L_literalsLong s := by
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  have ⟨b1, b2, b3, b4, b5, b6, b7, apS, apK⟩ := k.bufs
  have hl := hs.len; have hlo := hs.lo
  cases arch <;> (
  uz; zs; zj h1
  · rw [afterLit, ite_eq_left (by omega), k.none_]; exact corrupt keep
  zs; zj h2
  · rw [afterLit, ite_eq_left (by omega), k.none_]; exact corrupt keep
  have q := afterLit_ok k (c := c) h hs hr hdi (by omega) (by omega)
  have A : Cp W s.ax s.si c :=
    ⟨by omega, by omega, .inl (by omega), apart_of (fun x h1 h2 => apS x (by omega) (by omega)) (by omega) (by omega), by omega, by omega⟩
  zs; zj h3
  · exact litCall A q ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Cpd.zero⟩ rfl h14
  zs; zj h4
  · exact lit A q (k := 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Cpd.zero⟩ rfl (by dsimp only; omega)
  · zs; refine .jmp (litLoop A q (k := 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Cpd.zero⟩ rfl ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> omega)

set_option maxHeartbeats 1000000 in
theorem literalsChecked (k : Cont arch W M dict N P) {s : St} {out r t c} (h : Dyn W M out s) (hs : Src W M s.si r)
    (hr : r.length < N) (hdi : s.di = t) (h14 : s.r14 = c) (hc : c < 144115188075855872) :
    At arch W (P (afterLit dict (W.hi - W.lo) (t % 16) c r out)) .L_literalsChecked s := by
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  have ⟨b1, b2, b3, b4, b5, b6, b7, apS, apK⟩ := k.bufs
  have hl := hs.len; have hlo := hs.lo
  cases arch <;> (
  uz; zs; zj h1
  · exact literalsLong k (dy h) hs hr hdi h14
  zs; zj h2
  · exact literalsLong k (dy h) hs hr hdi h14
  zs; zj h3
  · exact literalsLong k (dy h) hs hr hdi h14
  zs
  refine .jmp (afterLit_ok k (c := c) h hs hr hdi (by omega) (by omega) _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩)
  · intro i h1 h2; dsimp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro i h1; dsimp only [put]
    repeat' split
    all_goals first | (exfalso; omega) | (congr 1; omega)
  · intro i h1; dsimp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
end Lz4.Decode.Dec
