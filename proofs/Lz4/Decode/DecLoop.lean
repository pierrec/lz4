import Lz4.Decode.DecDict
/-! A match, from its offset on: the ways that the main loop copies it, and `matchLen`, where the general code goes on. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length sequence sequences)
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop}

theorem and15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem afterOff_zero {cap nib src out} : afterOff dict cap nib 0 src out = none := by
  unfold afterOff; cases length nib src <;> simp [afterLen]

theorem Src.at {a b r} (h : Src W M a r) (e : b = a) : Src W M b r := e ▸ h

/-! ### Tactics -/
section
variable {code : Lab → List Ln} {E : Env Arg} {Q : St → Prop} {c : List Ln} {s : St}
/-- From here on only this much is known of the memory: a match is copied up to `q`, and nothing outside `dst` has changed. -/
theorem Runs.cutK {m0 : Nat → Byte} {D off} (q : Nat) (hA : Agree m0 D off s.m q) (hK : ∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → s.m a = m0 a)
    (h : ∀ m, Agree m0 D off m q → (∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → m a = m0 a) → Runs (machine E) code Q c { s with m := m }) :
    Runs (machine E) code Q c s := h s.m hA hK
/-- The same for a plain copy. -/
theorem Runs.cutC {m0 : Nat → Byte} {D a k} (hC : Cpd m0 s.m D a k) (h : ∀ m, Cpd m0 m D a k → Runs (machine E) code Q c { s with m := m }) :
    Runs (machine E) code Q c s := h s.m hC
theorem isIn {i} (_ : match i with | .mov .r14 (.r .di) | .shr .r14 .di _ => False | _ => True)
    (h : Runs (machine E) code Q (.i i :: c) s) : Runs (machine E) code Q (.i i :: c) s := h
end
/-- Run on to `nx`. -/
macro "zn" : tactic => `(tactic| repeat (refine isIn trivial ?_; z1))
/-- `Cpd` after the loads and stores of a whole copy. -/
macro "cpz" : tactic => `(tactic|
  (intro i
   dsimp only [put]
   repeat' first
     | split
     | (rw [byte_le _ _ (by omega)]; try dsimp only [put])
   all_goals first | (exfalso; omega) | rfl | (congr 1; omega)))
set_option hygiene false in
/-- After some stores of the match at `s0.ax`: it is copied up to `q`. -/
macro "cutk" s0:ident q:term : tactic => `(tactic|
  (refine Runs.cutK (W := W) (m0 := ($s0).m) (D := ($s0).ax) (off := off) $q (by bytes Mul.one)
     (by intro a ha; dsimp only [put]; repeat rw [ite_eq_right (by omega)]
         all_goals exact hK a ha) ?_
   clear hA hK; intro m hA hK; try dsimp only))

/-! ### The general code -/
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
    have := lengthLoop (.inr ⟨rfl, rfl⟩) (P := P) (s := s) k.bufs k.none_ (fun n r => afterLen dict (W.hi - W.lo) n off r out)
      144115188075855871 (r.length) (by omega) h
      (fun n r' a b z c l hs' hr' hn' => matchCheck k (dictOk k) (dy h) hs' (by omega) rfl (by omega) h10 (by omega) ho)
      r 15 s.si s.r12 (some (decide (s.r14 = 15))) (some (decide (s.r14 < 15))) (some (less s.r14 15)) hs (Nat.le_refl _) (by omega)
    rw [show s.r14 = 15 by omega] at this ⊢
    refine .jmp ?_
    have e14 : s.r14 = 15 := by omega
    simpa [Function.comp_def, ← e14] using this)

theorem closeSlow (k : Cont arch W M dict N P) {s : St} {out r nib off} (h : Dyn W M out s) (hs : Src W M s.si r) (hr : r.length < N)
    (h13 : s.r13 = nib) (hn : nib < 16) (h10 : s.r10 = off) (ho : off < 65536) :
    At arch W (P (afterOff dict (W.hi - W.lo) nib off r out)) .L_closeSlow s := by
  cases arch <;> (
  uz; zs; exact .jmp (matchLen k (dy h) hs hr h13 hn h10 ho))

theorem extSlow (k : Cont arch W M dict N P) {s : St} {out r off} (h : Dyn W M out s) (hs : Src W M s.si r) (hr : r.length < N)
    (h10 : s.r10 = off) (ho : off < 65536) :
    At arch W (P (afterOff dict (W.hi - W.lo) 15 off r out)) .L_extSlow s := by
  cases arch <;> (
  uz; zs; exact .jmp (matchLen k (dy h) hs hr rfl (by omega) h10 ho))

/-! ### The main loop -/
theorem afterOff_nib {cap nib off src out} (h : nib < 15) : afterOff dict cap nib off src out = afterLen dict cap nib off src out := by
  have e : length nib src = some (nib, src) := by unfold length; rw [ite_eq_right (by omega)]
  rw [afterOff, e, Option.bind_some]
theorem afterOff_ext {cap off x src out} (h : ¬ x.toNat = 255) :
    afterOff dict cap 15 off (x :: src) out = afterLen dict cap (15 + x.toNat) off src out := by
  have e : length 15 (x :: src) = some (15 + x.toNat, src) := by unfold length; rw [ite_eq_left rfl, lengthExt_end h]; rfl
  rw [afterOff, e, Option.bind_some]

/-- `offset` copies 8, 8 and 2 bytes, from at least 8 back. -/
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
/-- Short matches whose 18 bytes are all in `dict`. -/
theorem close (k : Cont arch W M dict N P) {s : St} {out x r nib off} (h : Dyn W M out s) (hs : Src W M s.si (x :: r))
    (hr : r.length + 1 < N) (h13 : s.r13 = nib) (hn : nib < 15) (h10 : s.r10 = off) (ho : off < 65536) (hdi : s.di = x.toNat)
    (hf : s.ax + 18 ≤ W.hi) : At arch W (P (afterOff dict (W.hi - W.lo) nib off (x :: r) out)) .L_close s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := k.bufs
  have dl := k.dlen; have hl := hs.len
  cases arch <;> (
  uz; zs; zj h1
  · exact closeSlow k (dy h) hs hr h13 (by omega) h10 ho
  zs; zj h2
  · exact closeSlow k (dy h) hs hr h13 (by omega) h10 ho
  zs; zj h3
  · exact closeSlow k (dy h) hs hr h13 (by omega) h10 ho
  zs; zj h4
  · exact closeSlow k (dy h) hs hr h13 (by omega) h10 ho
  have e0 := k.bufs.some (by omega)
  have o1 : out.length < off := by omega
  have o2 : 18 ≤ off - out.length := by omega
  have o3 : off - out.length ≤ W.khi - W.klo := by omega
  rw [show W.khi - W.klo + (W.org - W.lo) = W.khi - W.klo by omega]
  clear h1 h2 h3 h4 hist b0 og
  have ap := apart_of (a := W.khi - (off - out.length)) (c := 18) (D := s.ax) (fun x h1 h2 => apK x (by omega) (by omega)) (by omega) (by omega)
  clear bx r9 b1 b2 b7 apS apK keep bytes
  zm; zm; zm
  refine Runs.cutC (m0 := s.m) (D := s.ax) (a := W.khi - (off - out.length)) (k := 18) (by cpz) ?_
  intro m cp; dsimp only
  zn
  rw [afterOff_nib hn, afterLen, ite_eq_right (by omega)]
  exact k.nx _ _ _ _ s.si hr (h.dicted (c := nib + 4) k.bufs dl k.dict e0 (by omega) (by omega) (by omega) (by omega) hf cp rfl rfl rfl rfl rfl
    (by dsimp only; omega)) hs rfl hdi)

theorem extLoop (k : Cont arch W M dict N P) {s0 : St} {out y r off n} (h : Dyn W M out s0) (hs : Src W M (s0.si + 1) (y :: r))
    (hr : r.length + 1 < N) (o64 : 64 ≤ off) (ho : off ≤ out.length) (hf : s0.ax + n + 64 ≤ W.hi) {s : St}
    (cx : s.cx = s0.cx) (dx : s.dx = s0.dx) (bx : s.bx = s0.bx) (r8 : s.r8 = s0.r8) (r9 : s.r9 = s0.r9) (si : s.si = s0.si)
    (hdi : s.di = y.toNat) (h11 : s.r11 + off = s.ax) (h14 : s.r14 = s0.ax + n) (h1 : s0.ax ≤ s.ax) (h2 : s.ax < s0.ax + n)
    (hA : Agree s0.m s0.ax off s.m s.ax) (hK : ∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → s.m a = s0.m a) :
    At arch W (P (some (y :: r, Block.copyMatch dict off n out))) .L_extLoop s := by
  have hx := h.ax; have hc := h.cx; have hg := h.og; have := k.bufs.dhi; have := k.bufs.shi; have hl := hs.len; have o0 : 0 < off := by omega
  generalize hj : s0.ax + n - s.ax = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  cases arch <;> (
  uz; zm; cutk s0 (s.ax + 64)
  zs; zj h3
  · refine ih (s0.ax + n - (s.ax + 64)) (by omega) cx dx bx r8 r9 si hdi ?_ h14 ?_ ?_ hA hK rfl <;> dsimp only <;> omega
  · zn
    exact k.nx _ _ _ _ (s0.si + 1) hr (h.matched (n := n) (off := off) o0 ho (by omega) cx dx bx r8 r9 h14
      (fun i hi => hA i (by omega)) hK) hs (by dsimp only; omega) hdi)

/-- Matches of 65 bytes and more. -/
theorem ext65 (k : Cont arch W M dict N P) {s : St} {out x y r off} (h : Dyn W M out s) (hs : Src W M s.si (x :: y :: r))
    (hr : r.length + 2 < N) (h10 : s.r10 = off) (ho : off < 65536) (h14 : s.r14 = x.toNat) (hdi : s.di = y.toNat) :
    At arch W (P (afterOff dict (W.hi - W.lo) 15 off (x :: y :: r) out)) .L_ext65 s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have := k.bufs.dhi; have xl := x.isLt
  cases arch <;> (
  uz; zs; zj h1
  · exact extSlow k (dy h) hs hr h10 ho
  zs; zj h2
  · exact extSlow k (dy h) hs hr h10 ho
  zs; zj h3
  · exact extSlow k (dy h) hs hr h10 ho
  zs; zj h4
  · exact extSlow k (dy h) hs hr h10 ho
  zs
  rw [afterOff_ext (by omega), afterLen, ite_eq_right (by omega)]
  refine .jmp (extLoop k (s0 := s) (n := 15 + x.toNat + 4) h hs.tail (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl hdi
    ?_ ?_ ?_ ?_ ?_ fun _ _ => rfl) <;> (try dsimp only) <;> first
    | omega
    | (intro i hi; unfold spec; rw [dite_eq_right (by omega)]))

set_option maxHeartbeats 1000000 in
/-- Matches of 19 to 64 bytes. -/
theorem ext (k : Cont arch W M dict N P) {s : St} {out x y r off} (h : Dyn W M out s) (hs : Src W M s.si (x :: y :: r))
    (hr : r.length + 2 < N) (h10 : s.r10 = off) (ho : off < 65536) :
    At arch W (P (afterOff dict (W.hi - W.lo) 15 off (x :: y :: r) out)) .L_ext s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have := k.bufs.dhi; have := k.bufs.shi
  have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl
  have ex : s.m s.si = x := (h.src k.bufs hlo (by omega)).trans hs.head
  have ey : s.m (s.si + 1) = y := (h.src k.bufs (by omega) (by omega)).trans hs.tail.head
  have xl := x.isLt; have yl := y.isLt
  have hA : Agree s.m s.ax off s.m s.ax := by
    intro i hi; unfold spec; rw [dite_eq_right (by omega)]
  have hK : ∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → s.m a = s.m a := fun _ _ => rfl
  cases arch <;> (
  uz; z1; rw [le1, ex]; z1; rw [le1, ey]; zs; zj h1
  · exact ext65 k (dy h) hs hr h10 ho rfl rfl
  zs; zj h2
  · exact extSlow k (dy h) hs hr h10 ho
  zs; zj h3
  · exact extSlow k (dy h) hs hr h10 ho
  zs; zj h4
  · exact extSlow k (dy h) hs hr h10 ho
  have o0 : 0 < off := by omega
  zm; cutk s (s.ax + 32)
  zm; cutk s (s.ax + 64)
  zn
  rw [afterOff_ext (by omega), afterLen, ite_eq_right (by omega)]
  exact k.nx _ _ _ _ (s.si + 1) (by omega) (h.matched (n := 15 + x.toNat + 4) (off := off) o0 (by omega) (by omega) rfl rfl rfl rfl rfl
    (by dsimp only; omega) (fun i hi => hA i (by omega)) hK) hs.tail (by dsimp only) rfl)

set_option maxHeartbeats 1000000 in
/-- From `offset`, with the offset at `p` and the byte after it loaded. -/
theorem offset_ (k : Cont arch W M dict N P) {s : St} {out r nib p} {lo hi' x y : Byte} (h : Dyn W M out s)
    (hs : Src W M p (lo :: hi' :: x :: y :: r)) (hp : s.si = p + 2) (hr : r.length + 2 < N) (h13 : s.r13 = nib) (hn : nib < 16)
    (hdi : s.di = x.toNat) (hf : s.ax + 18 ≤ W.hi) :
    At arch W (P (afterOff dict (W.hi - W.lo) nib (lo.toNat + 256 * hi'.toNat) (x :: y :: r) out)) .L_offset s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have := k.bufs.dhi; have := k.bufs.shi
  have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl
  have e0 : s.m p = lo := (h.src k.bufs hlo (by omega)).trans hs.head
  have e1 : s.m (p + 1) = hi' := (h.src k.bufs (by omega) (by omega)).trans hs.tail.head
  have l0 := lo.isLt; have l1 := hi'.isLt
  have hs2 : Src W M s.si (x :: y :: r) := hs.tail.tail.at (by omega)
  have ho : lo.toNat + 256 * hi'.toNat < 65536 := by omega
  cases arch <;> (
  uz; z1; rw [show s.si - 2 = p by omega, le2, e0, e1]
  revert ho; generalize lo.toNat + 256 * hi'.toNat = off; intro ho
  zs; zj h1
  · obtain rfl : nib = 15 := by omega
    exact ext k (dy h) hs2 hr rfl ho
  zs; zj h2
  · exact close k (dy h) hs2 hr h13 (by omega) rfl ho hdi hf
  zs; zj h3
  · exact close k (dy h) hs2 hr h13 (by omega) rfl ho hdi hf
  zs; zj h4
  · exact close k (dy h) hs2 hr h13 (by omega) rfl ho hdi hf
  zn
  rw [afterOff_nib (by omega), afterLen, ite_eq_right (by omega)]
  refine k.nx _ _ _ _ s.si hr (h.matched (n := nib + 4) (off := off) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl
    (by dsimp only; omega) ?_ ?_) hs2 rfl hdi
  · intro i hi; exact short_copy (m := s.m) (D := s.ax) (off := off) (by omega) (by omega) i (by omega)
  · intro a ha; dsimp only [put]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
end Lz4.Decode.Dec
