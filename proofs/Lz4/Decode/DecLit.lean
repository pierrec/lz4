import Lz4.Decode.DecLoop
/-! The literal side of a sequence, and all of one sequence. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length sequence sequences decode)
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop}

theorem matchSlow (k : Cont arch W M dict N P) {s : St} {out r t} (h : Dyn W M out s)
    (hs : Src W M s.si r) (hr : r.length < N) (hdi : s.di = t) :
    At arch W (P (afterMatch dict (W.hi - W.lo) (t % 16) r out)) .L_matchSlow s := by
  have hl := hs.len; have := k.bufs.shi; have hlo := hs.lo
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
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

theorem four {l : List Byte} (h : 4 ≤ l.length) : ∃ a b c d r, l = a :: b :: c :: d :: r := by
  match l, h with
  | a :: b :: c :: d :: r, _ => exact ⟨a, b, c, d, r, rfl⟩

theorem match_ (k : Cont arch W M dict N P) {s : St} {out r t} (h : Dyn W M out s)
    (hs : Src W M s.si r) (hr : r.length < N) (hdi : s.di = t) :
    At arch W (P (afterMatch dict (W.hi - W.lo) (t % 16) r out)) .L_match s := by
  have hl := hs.len; have := k.bufs.shi; have hlo := hs.lo
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  cases arch <;> (
  uz; zs; zj h1
  · exact matchSlow k (dy h) hs hr hdi
  zs; zj h2
  · exact matchSlow k (dy h) hs hr hdi
  obtain ⟨lo, hi', x, y, r, rfl⟩ := four (l := r) (by omega)
  simp only [List.length_cons] at hl hr
  have ex : s.m (s.si + 2) = x := (h.src k.bufs (by omega) (by omega)).trans hs.tail.tail.head
  zs
  exact .jmp (offset_ k (p := s.si) (dy h) hs rfl (by omega) (by dsimp only; rw [and15]; omega) (by omega)
    (by dsimp only; rw [le1, ex]) (by dsimp only; omega)))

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
  hk : ∀ i, ¬ (W.org ≤ i ∧ i < W.hi) → t.m i = s0.m i

theorem LQ.of {Q : St → Prop} {s0 : St} {a c : Nat} (A : Cp W s0.ax a c) (hq : ∀ t : St, LQ W s0 a c t → At arch W Q .L_match t) :
    Cq arch W Q false s0 s0.ax a c := fun t h hs => hq t (by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, di, ax, m⟩ := h
  refine ⟨cx, dx, bx, r8, r9, di, hs rfl, ax, ?_, ?_, ?_⟩ <;> intro i
  · intro h1 h2; rw [m, ite_eq_right (by omega)]
  · intro h1; rw [m, ite_eq_left (by omega)]; congr 1; omega
  · intro h1; rw [m, ite_eq_right (by omega)])

theorem Src.take {a r} (h : Src W M a r) {c i} (hi : i < c) (hc : c ≤ r.length) : (r.take c).getD i 0 = M (a + i) := by
  rw [h.at_ i (by omega)]; simp [List.getD_eq_getElem?_getD, hi]

theorem Dyn.lits {out r s t a c} (h : Dyn W M out s) (hs : Src W M a r) (hc : c ≤ r.length) (hf : s.ax + c ≤ W.hi)
    (keep : ∀ i, i < c → s.m (a + i) = M (a + i)) (q : LQ W s a c t) : Dyn W M (out ++ r.take c) t := by
  refine h.app (c := c) (by simp; omega) hf q.cx q.dx q.bx q.r8 q.r9 q.ax ?_ q.m1 ?_ q.hk
  · intro i hi; rw [getD_app, ite_eq_left hi]
  · intro i hi; rw [q.m2 i hi, getD_app, ite_eq_right (by omega), Nat.add_sub_cancel_left, hs.take hi hc, keep i hi]

theorem afterLit_ok (k : Cont arch W M dict N P) {s : St} {out r t c} (h : Dyn W M out s) (hs : Src W M s.si r)
    (hr : r.length < N) (hdi : s.di = t) (hc : c ≤ r.length) (hf : s.ax + c ≤ W.hi) :
    ∀ u : St, LQ W s s.si c u → At arch W (P (afterLit dict (W.hi - W.lo) (t % 16) c r out)) .L_match u := by
  intro u q
  have := h.ax; have hl := hs.len; have hlo := hs.lo
  rw [afterLit, ite_eq_right (by omega)]
  refine match_ k (h.lits hs hc hf (fun i hi => h.src k.bufs (by omega) (by omega)) q) ?_ ?_ (q.di.trans hdi)
  · rw [q.si]; exact hs.drop c hc
  · simp only [List.length_drop]; omega

theorem literalsLong (k : Cont arch W M dict N P) {s : St} {out r t c} (h : Dyn W M out s) (hs : Src W M s.si r)
    (hr : r.length < N) (hdi : s.di = t) (h14 : s.r14 = c) :
    At arch W (P (afterLit dict (W.hi - W.lo) (t % 16) c r out)) .L_literalsLong s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := k.bufs
  have hl := hs.len; have hlo := hs.lo
  cases arch <;> (
  uz; zs; zj h1
  · rw [afterLit, ite_eq_left (by omega), k.none_]; exact corrupt keep
  zs; zj h2
  · rw [afterLit, ite_eq_left (by omega), k.none_]; exact corrupt keep
  have A : Cp W s.ax s.si c :=
    ⟨by omega, by omega, .inl (by omega), apart_of (fun x h1 h2 => apS x (by omega) (by omega)) (by omega) (by omega), by omega, by omega⟩
  have q := LQ.of A (afterLit_ok k h hs hr hdi (by omega) (by omega))
  zs; zj h3
  · exact copyCall A q ⟨rfl, rfl, rfl, rfl, rfl, Eq.refl s.di, rfl, Cpd.zero⟩ rfl h14
  zs; zj h4
  · exact copy16 A q (k := 0) ⟨rfl, rfl, rfl, rfl, rfl, Eq.refl s.di, rfl, Cpd.zero⟩ rfl (by dsimp only; omega)
  · zs; refine .jmp (copyLoop A q (k := 0) ⟨rfl, rfl, rfl, rfl, rfl, Eq.refl s.di, rfl, Cpd.zero⟩ rfl ?_ ?_ ?_ fun _ => ?_) <;> (try dsimp only [cond]) <;> omega)

set_option maxHeartbeats 1000000 in
theorem literalsChecked (k : Cont arch W M dict N P) {s : St} {out r t c} (h : Dyn W M out s) (hs : Src W M s.si r)
    (hr : r.length < N) (hdi : s.di = t) (h14 : s.r14 = c) (hc : c < 144115188075855872) :
    At arch W (P (afterLit dict (W.hi - W.lo) (t % 16) c r out)) .L_literalsChecked s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := k.bufs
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
