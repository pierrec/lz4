/-! Bytes in memory and 64-bit arithmetic, on natural numbers. -/
namespace Lz4

abbrev Byte := BitVec 8
notation "W64" => 18446744073709551616

inductive Arch | amd64 | arm64

/-- The little-endian number in `w` bytes at `a`. -/
def le (m : Nat → Byte) (a : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (m a).toNat + 256 * le m (a + 1) w
def byteOf (v j : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ j)
/-- Memory after storing bytes `0 … w-1` of `v` at `a`. -/
def put (m : Nat → Byte) (a w : Nat) (v : Nat → Byte) : Nat → Byte :=
  fun i => if a ≤ i ∧ i < a + w then v (i - a) else m i

/-- 64-bit product, and shift left. Irreducible, as Lean must not try to compute them. -/
@[irreducible] def mul64 (a b : Nat) : Nat := a * b % W64
@[irreducible] def shl64 (a k : Nat) : Nat := (a <<< (k % 64)) % W64
/-- Two large immediates, named for the same reason. -/
@[irreducible] def x0101010101010101 : Nat := 0x0101010101010101
@[irreducible] def x1000100010001 : Nat := 0x0001000100010001

/-! ### Arithmetic that does not wrap -/
theorem ea_pos {a x d : Nat} (h : a + x + (OfNat.ofNat d : Nat) < W64) :
    (((a : Int) + (x : Int) + no_index (OfNat.ofNat d : Int)) % W64).toNat = a + x + (OfNat.ofNat d : Nat) := by
  show (((a : Int) + (x : Int) + (d : Int)) % W64).toNat = a + x + d; have : a + x + d < W64 := h; omega
theorem ea_zero {a x : Nat} (h : a + x < W64) : (((a : Int) + (x : Int) + 0) % W64).toNat = a + x := by omega
theorem ea_neg {a x d : Nat} (h : a + x < W64) (h' : (OfNat.ofNat d : Nat) ≤ a + x) :
    (((a : Int) + (x : Int) + -(no_index (OfNat.ofNat d : Int))) % W64).toNat = a + x - (OfNat.ofNat d : Nat) := by
  show (((a : Int) + (x : Int) + -(d : Int)) % W64).toNat = a + x - d; have : d ≤ a + x := h'; omega
theorem sub_nw {a b : Nat} (h : a < W64) (h' : b ≤ a) : (((a : Int) - (b : Int)) % W64).toNat = a - b := by omega
theorem dec_nw {a : Nat} (h : a < W64) (h' : 1 ≤ a) : (((a : Int) - 1) % W64).toNat = a - 1 := by omega
theorem mod_nw {a : Nat} (h : a < W64) : a % W64 = a := Nat.mod_eq_of_lt h
/-- Drops each `% 2^64` that omega shows does nothing. -/
macro "nw" : tactic => `(tactic| try simp (disch := omega) only [ea_pos, ea_neg, ea_zero, sub_nw, dec_nw, mod_nw, Nat.add_zero])

/-! ### Bytes -/
theorem byte_le (m : Nat → Byte) (a : Nat) {w j : Nat} (h : j < w) : byteOf (le m a w) j = m (a + j) := by
  induction w generalizing a j with
  | zero => omega
  | succ w ih =>
    have b := (m a).isLt
    cases j with
    | zero => apply BitVec.eq_of_toNat_eq; simp only [byteOf, le, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one, Nat.add_zero]; omega
    | succ j =>
      have := ih (a + 1) (by omega : j < w)
      rw [show a + (j + 1) = a + 1 + j by omega, ← this]
      simp only [byteOf, le, Nat.pow_succ, Nat.mul_comm (256 ^ j), ← Nat.div_div_eq_div_mul]
      congr 2; omega

theorem le_lt (m : Nat → Byte) (a w : Nat) : le m a w < 256 ^ w := by
  induction w generalizing a with
  | zero => simp [le]
  | succ w ih => have := ih (a + 1); have := (m a).isLt; rw [Nat.pow_succ]; simp only [le]; omega

theorem byteOf_eq {v u j k : Nat} (h : v / 256 ^ j % 256 = u / 256 ^ k % 256) : byteOf v j = byteOf u k := by
  apply BitVec.eq_of_toNat_eq; simpa only [byteOf, BitVec.toNat_ofNat] using h

theorem byteOf_ext {n : Nat} {w : BitVec n} {k j : Nat} (e : w.toNat = k) : byteOf k j = w.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, e, byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem le_congr {m m' : Nat → Byte} {a w} (h : ∀ j, j < w → m (a + j) = m' (a + j)) : le m a w = le m' a w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    simp only [le]; rw [ih (a := a + 1) fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact h _ (by omega)]
    have := h 0 (by omega); simp only [Nat.add_zero] at this; rw [this]

theorem le_byteOf (u a : Nat) (w : Nat) : ∀ j, le (fun i => byteOf u (i - a)) (a + j) w = u / 256 ^ j % 256 ^ w := by
  induction w with
  | zero => intro j; simp [le, Nat.mod_one]
  | succ w ih =>
    intro j
    simp only [le]
    rw [show a + j + 1 = a + (j + 1) by omega, ih, Nat.add_sub_cancel_left, byteOf, BitVec.toNat_ofNat, Nat.pow_succ 256 j,
      ← Nat.div_div_eq_div_mul, Nat.pow_succ 256 w, Nat.mul_comm (256 ^ w), Nat.mod_mul]

end Lz4
