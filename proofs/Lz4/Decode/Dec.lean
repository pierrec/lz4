import Lz4.Decode.Frame
import Lz4.Spec.Format
/-! What the proofs of the decoder's blocks share. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length copyMatch sequence sequences)

/-- `dict` is not right before `dst`, unless it is empty, or it counts as output. A name of its own, as omega would try each case at every
step. -/
def Hist (W : World) : Prop := W.lo = W.org ∧ (W.khi = W.org → W.klo = W.org) ∨ W.klo = W.lo ∧ W.khi = W.lo

/-- What is assumed of the buffers. -/
structure Bufs (W : World) : Prop where
  dst : W.lo ≤ W.org
  org : W.org ≤ W.hi
  src : W.slo ≤ W.shi
  dict : W.klo ≤ W.khi
  dhi : W.hi < 281474976710656
  shi : W.shi < 281474976710656
  khi : W.khi < 281474976710656
  /-- `dst` is empty, or not at the very bottom of memory. -/
  low : W.org = W.hi ∨ 32 ≤ W.org
  apartS : ∀ a, W.slo ≤ a → a < W.shi → ¬ (W.org ≤ a ∧ a < W.hi)
  apartK : ∀ a, W.klo ≤ a → a < W.khi → ¬ (W.org ≤ a ∧ a < W.hi)
  hist : Hist W

/-- How the code tells whether there is anything in `dict` apart from the output. -/
theorem Bufs.none (B : Bufs W) (h : W.klo = W.lo) (h1 : W.org < W.hi) : W.khi = W.klo := by
  have := B.dict; have := B.apartK W.klo (Nat.le_refl _); have := B.hist; unfold Hist at this; omega
theorem Bufs.some (B : Bufs W) (h : ¬ W.klo = W.lo) : W.lo = W.org := by
  have := B.hist; unfold Hist at this; omega

/-- From `a` to the end of `src` is `r`. -/
structure Src (W : World) (M : Nat → Byte) (a : Nat) (r : List Byte) : Prop where
  lo : W.slo ≤ a
  len : a + r.length = W.shi
  at_ : ∀ i, i < r.length → M (a + i) = r.getD i 0

/-- The decoder between two steps: `out` is from `lo` on, `ax` is after it, and nothing outside `dst` has changed. -/
structure Dyn (W : World) (M : Nat → Byte) (out : List Byte) (s : St) : Prop where
  cx : s.cx = W.lo
  dx : s.dx = W.hi
  r8 : s.r8 = W.shi
  bx : s.bx = 0 ∨ s.bx + 32 = W.hi
  r9 : s.r9 = 0 ∨ s.r9 + 15 = W.shi
  ax : s.ax = W.lo + out.length
  og : W.org ≤ s.ax
  hi : s.ax ≤ W.hi
  keep : ∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → s.m a = M a
  bytes : ∀ i, i < out.length → s.m (W.lo + i) = out.getD i 0

/-- What `decodeBlock` returns and leaves, where the spec says `o`. -/
def Post (W : World) (M : Nat → Byte) (o : Option (List Byte)) (t : St) : Prop :=
  (∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → t.m a = M a) ∧
  match o with
  | some out => W.org - W.lo + t.o0 = out.length ∧ out.length ≤ W.hi - W.lo ∧ ∀ i, i < out.length → t.m (W.lo + i) = out.getD i 0
  | none => t.o0 = 18446744073709551615

variable {arch : Arch}
variable {W : World} {M : Nat → Byte}

theorem Src.head {a b r} (h : Src W M a (b :: r)) : M a = b := by
  have := h.at_ 0 (by simp); simpa using this
theorem Src.tail {a b r} (h : Src W M a (b :: r)) : Src W M (a + 1) r := by
  refine ⟨by have := h.lo; omega, by have := h.len; simp only [List.length_cons] at this; omega, fun i hi => ?_⟩
  have := h.at_ (i + 1) (by simp only [List.length_cons]; omega)
  rw [show a + 1 + i = a + (i + 1) by omega, this]; simp
theorem Src.drop {a r} (h : Src W M a r) (k : Nat) (hk : k ≤ r.length) : Src W M (a + k) (r.drop k) := by
  refine ⟨by have := h.lo; omega, by have := h.len; simp only [List.length_drop]; omega, fun i hi => ?_⟩
  simp only [List.length_drop] at hi
  rw [Nat.add_assoc, h.at_ _ (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem Dyn.src (ok : Bufs W) {out s} (h : Dyn W M out s) {a} (h1 : W.slo ≤ a) (h2 : a < W.shi) : s.m a = M a :=
  h.keep a (ok.apartS a h1 h2)
theorem le1 (m : Nat → Byte) (a : Nat) : le m a 1 = (m a).toNat := by simp [le]
theorem le2 (m : Nat → Byte) (a : Nat) : le m a 2 = (m a).toNat + 256 * (m (a + 1)).toNat := by simp [le]

set_option hygiene false in
/-- `Dyn` of a state with the same buffers and fixed registers. -/
macro "dy" h:term : term => `(⟨($h).cx, ($h).dx, ($h).r8, ($h).bx, ($h).r9, ($h).ax, ($h).og, ($h).hi, ($h).keep, ($h).bytes⟩)

theorem corrupt {s : St} (h : ∀ a, ¬ (W.org ≤ a ∧ a < W.hi) → s.m a = M a) :
    At arch W (Post W M none) .L_corrupt s := by
  cases arch <;> (
  uz; zs; exact .ret ⟨h, rfl⟩)

theorem done (ok : Bufs W) {out} {s : St} (h : Dyn W M out s) :
    At arch W (Post W M (some out)) .L_done s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h; have := ok.dhi; have := ok.dst
  cases arch <;> (
  uz; zs; exact .ret ⟨keep, by dsimp only; omega, by omega, bytes⟩)

theorem lengthExt_nil : lengthExt [] = none := rfl
theorem lengthExt_255 {b r} (h : b.toNat = 255) : lengthExt (b :: r) = (lengthExt r).map fun (n, r) => (255 + n, r) := by
  rw [lengthExt, ite_eq_left h]
theorem lengthExt_end {b r} (h : ¬ b.toNat = 255) : lengthExt (b :: r) = some (b.toNat, r) := by
  rw [lengthExt, ite_eq_right h]

/-- `litExtLoop` and `matchExtLoop` add up the rest of a length. `F` is the spec from there on. -/
theorem lengthLoop {l₀ l₁} (which : l₀ = .L_litExtLoop ∧ l₁ = .L_literalsChecked ∨ l₀ = .L_matchExtLoop ∧ l₁ = .L_matchCheck)
    (ok : Bufs W) {out} {s : St} {X : Type} {P : Option X → St → Prop} (hP : P none = Post W M none)
    (F : Nat → List Byte → Option X) (B N : Nat) (hB : B < 144115188075855872) (h : Dyn W M out s)
    (hF : ∀ n r a b z c l, Src W M a r → r.length < N → n ≤ B →
      At arch W (P (F n r)) l₁ ({ s with si := a, r14 := n, r12 := b, zf := z, cf := c, lt := l })) :
    ∀ r acc a b z c l, Src W M a r → r.length ≤ N → acc + 255 * r.length ≤ B →
      At arch W (P ((lengthExt r).bind fun (n, r) => F (acc + n) r)) l₀
        ({ s with si := a, r14 := acc, r12 := b, zf := z, cf := c, lt := l }) := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have := ok.shi
  intro r
  induction r with
  | nil =>
    intro acc a b z c l hs hN hA
    have hl := hs.len; simp only [List.length_nil] at hl
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases arch <;> (
    uz; zs; zj h1
    · rw [lengthExt_nil, Option.bind_none, hP]; exact corrupt keep
    · omega)
  | cons x r ih =>
    intro acc a b z c l hs hN hA
    have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl hN hA
    have hx : s.m a = x := (h.src ok hlo (by omega)).trans hs.head
    have xl := x.isLt
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases arch <;> (
    uz; zs; zj h1
    · omega
    · z1; rw [le1, hx]; zs; zj h2
      · rw [lengthExt_255 h2, h2]
        have := ih (acc + 255) (a + 1) 255 (some (decide (255 = 255))) (some (decide (255 < 255))) (some (less 255 255)) hs.tail (by omega) (by omega)
        simp only [Option.bind_map, Function.comp_def, ← Nat.add_assoc] at this ⊢
        simpa using this
      · rw [lengthExt_end h2, Option.bind_some]
        exact .jmp (hF _ _ _ _ _ _ _ hs.tail (show r.length < N by omega) (by omega)))
end Lz4.Decode.Dec
