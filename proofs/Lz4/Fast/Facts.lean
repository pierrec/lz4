import Lz4.Mem
import Lz4.Go.Fast
/-! What the proofs of `compressBlockChunk` on the two architectures share: its arguments, and facts about bytes, bits, the hash
table and the parts of a sequence. -/
namespace Lz4.Fast
open VG (Mem Addr Region InRegions)
open Fmt (b nib ext encSeq)
open Lz4.Enc (piece Inv bound)
variable {src : List Byte}

inductive Arg | dstBase | dstLen | srcBase | srcLen | table | inUse | si | stop | di | anchor

/-- What does not change: `dst`, `src`, the two tables' addresses, the other arguments, and how many entries `use` has: none if it is nil. -/
structure World where
  (dlo dhi slo shi tab use si stop di anc ul : Nat)
def World.arg (W : World) : Arg → Nat
  | .dstBase => W.dlo | .dstLen => W.dhi - W.dlo | .srcBase => W.slo | .srcLen => W.shi - W.slo
  | .table => W.tab | .inUse => W.use | .si => W.si | .stop => W.stop | .di => W.di | .anchor => W.anc

/-- `a < b` as signed 64-bit numbers. -/
@[irreducible] def slt (a b : Nat) : Bool := decide ((a + 9223372036854775808) % W64 < (b + 9223372036854775808) % W64)
/-- The lowest bit set. -/
@[irreducible] def low (x : Nat) : Nat := ((List.range 64).find? x.testBit).getD 0
@[irreducible] def xor64 (a b : Nat) : Nat := a ^^^ b
@[irreducible] def bit (h : Nat) : Nat := 2 ^ (h % 32)
/-- Replace entry `h`. -/
def upd (f : Nat → Nat) (h v : Nat) : Nat → Nat := fun i => if i = h then v else f i

/-- `w` bytes at `a` are in `dst`, or in `src`. -/
@[reducible] def InD (W : World) (a w : Nat) : Prop := W.dlo ≤ a ∧ a + w ≤ W.dhi
@[reducible] def InS (W : World) (a w : Nat) : Prop := W.slo ≤ a ∧ a + w ≤ W.shi
/-! ### Bytes -/
theorem le_lt (m : Nat → Byte) (a w : Nat) : le m a w < 256 ^ w := Lz4.le_lt m a w
theorem le_split (m : Nat → Byte) (k : Nat) : ∀ a n, le m a (k + n) = le m a k + 256 ^ k * le m (a + k) n := by
  induction k with
  | zero => intro a n; simp [le]
  | succ k ih =>
    intro a n
    rw [show k + 1 + n = (k + n) + 1 by omega]
    simp only [le]; rw [ih, show a + 1 + k = a + (k + 1) by omega, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]; omega
theorem le_shift (m : Nat → Byte) (a : Nat) {k n : Nat} : le m a (k + n) / 256 ^ k = le m (a + k) n := by
  rw [le_split, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt (le_lt m a k)]; rfl
theorem le_trunc (m : Nat → Byte) (a : Nat) {k n : Nat} : le m a (k + n) % 256 ^ k = le m a k := by
  rw [le_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (le_lt m a k)]
theorem le_eq {m m' : Nat → Byte} {a b w : Nat} (h : le m a w = le m' b w) : ∀ j, j < w → m (a + j) = m' (b + j) := by
  intro j hj; rw [← byte_le m a hj, ← byte_le m' b hj, h]

theorem low_spec {x : Nat} (h0 : x ≠ 0) (h : x < W64) : low x < 64 ∧ ∀ i, i < low x → x.testBit i = false := by
  unfold low
  cases e : (List.range 64).find? x.testBit with
  | none =>
    rw [List.find?_eq_none] at e
    refine absurd (Nat.eq_of_testBit_eq fun i => ?_) h0
    rw [Nat.zero_testBit]
    by_cases hi : i < 64
    · simpa using e i (List.mem_range.2 hi)
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x < 2 ^ 64 from h) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
  | some k =>
    rw [Option.getD_some]
    obtain ⟨_, as, bs, e2, e3⟩ := List.find?_eq_some_iff_append.1 e
    have hk := List.mem_range.1 (List.mem_of_find?_eq_some e)
    refine ⟨hk, fun i hi => ?_⟩
    have : i ∈ as := by
      have la : as.length = k := by
        have q := congrArg (·[as.length]?) e2
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at q
        obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 q
        simpa using q
      have q := congrArg (·[i]?) e2
      simp only [List.getElem?_append_left (show i < as.length by omega)] at q
      rw [List.getElem?_eq_getElem (by simp; omega)] at q
      simp only [List.getElem_range] at q
      exact List.mem_of_getElem? q.symm
    simpa using e3 i this

theorem low_set {x : Nat} (h0 : x ≠ 0) (h : x < W64) : x.testBit (low x) = true := by
  unfold low
  cases e : (List.range 64).find? x.testBit with
  | none =>
    rw [List.find?_eq_none] at e
    refine absurd (Nat.eq_of_testBit_eq fun i => ?_) h0
    rw [Nat.zero_testBit]
    by_cases hi : i < 64
    · simpa using e i (List.mem_range.2 hi)
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x < 2 ^ 64 from h) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
  | some k => exact List.find?_some e
/-- The bytes below the first one that differs are the same. -/
theorem xor_bytes {m : Nat → Byte} {a b : Nat} (h : le m a 8 ≠ le m b 8) :
    low (xor64 (le m a 8) (le m b 8)) / 8 < 8 ∧
      ∀ j, j < low (xor64 (le m a 8) (le m b 8)) / 8 → m (a + j) = m (b + j) := by
  have la := le_lt m a 8; have lb := le_lt m b 8
  have hx : xor64 (le m a 8) (le m b 8) = le m a 8 ^^^ le m b 8 := by unfold xor64; rfl
  rw [hx]
  have ⟨h1, h2⟩ := low_spec (x := le m a 8 ^^^ le m b 8)
    (fun e => h (Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) e; simpa using this))
    (Nat.xor_lt_two_pow (n := 64) la lb)
  refine ⟨by omega, fun j hj => ?_⟩
  rw [← byte_le m a (show j < 8 by omega), ← byte_le m b (show j < 8 by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteOf, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [show 256 ^ j = 2 ^ (8 * j) by rw [Nat.pow_mul], Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have := h2 (i + 8 * j) (by omega)
  simpa using this

/-! ### The hash table -/
/-- No entry in use is past `p`. If `n`, there is no bitmap, and all are in use. -/
def Tab (n : Prop) (t u : Nat → Nat) (p : Nat) : Prop := ∀ h, h < 65536 → n ∨ (u (h / 32)).testBit (h % 32) = true → t h ≤ p
theorem Tab.mono {n t u p q} (h : Tab n t u p) (hq : p ≤ q) : Tab n t u q := fun i a b => Nat.le_trans (h i a b) hq
theorem and_bit (w h : Nat) : (w &&& bit h != 0) = w.testBit (h % 32) := by
  unfold bit
  cases e : w.testBit (h % 32)
  · have : w &&& 2 ^ (h % 32) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases c : h % 32 = i
      · rw [← c, e]; rfl
      · simp [c]
    rw [this]; rfl
  · have : w &&& 2 ^ (h % 32) ≠ 0 := fun z => by
      have := congrArg (·.testBit (h % 32)) z
      simp [Nat.testBit_and, e, Nat.testBit_two_pow] at this
    simpa using this
/-- The bitmap with entry `k` in use. `z` is for the search loop that leaves it alone. -/
@[reducible] def updu (z : Bool) (u : Nat → Nat) (k : Nat) : Nat → Nat := match z with
  | false => upd u (k / 32) ((u (k / 32) ||| bit k) % 4294967296 % 256 ^ 4)
  | true => u
theorem Tab.put {n t u p} (h : Tab n t u p) (z : Bool) (hz : z = true → n) {k v : Nat} (hv : v ≤ p) :
    Tab n (upd t k (v % 256 ^ 2)) (updu z u k) p := by
  intro i hi b
  simp only [upd] at b ⊢
  by_cases e : i = k
  · rw [ite_eq_left e]; have := Nat.mod_le v (256 ^ 2); omega
  · rw [ite_eq_right e]
    refine h i hi ?_
    cases z
    case true => exact .inl (hz rfl)
    refine b.imp id fun b => ?_
    simp only [updu, upd] at b
    by_cases e2 : i / 32 = k / 32
    · rw [ite_eq_left e2, show 256 ^ 4 = 4294967296 from rfl, Nat.mod_mod, show 4294967296 = 2 ^ 32 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_or] at b
      unfold bit at b
      rw [Nat.testBit_two_pow] at b
      have : ¬ k % 32 = i % 32 := by omega
      simp only [this, decide_false, Bool.or_false, Bool.and_eq_true] at b
      rw [e2]; exact b.2
    · rw [ite_eq_right e2] at b; exact b

theorem hash_lt (a b : Nat) : mul64 a b / 2 ^ 48 < 65536 := by
  have : mul64 a b < W64 := by unfold mul64; exact Nat.mod_lt _ (by omega)
  omega
theorem and_ffff (x : Nat) : x &&& 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
/-- What is assumed of the buffers. `M` is memory at the start. -/
structure Ctx (W : World) (src : List Byte) (M : Nat → Byte) : Prop where
  shi : W.shi = W.slo + src.length
  smem : ∀ i, i < src.length → M (W.slo + i) = src.getD i 0
  dst : W.dlo ≤ W.dhi
  stop' : W.stop + 14 ≤ src.length
  shi' : W.shi < 281474976710656
  dhi' : W.dhi < 281474976710656
  ul : W.use ≠ 0 → W.ul = 2048
  apart : ∀ a, W.slo ≤ a → a < W.shi → ¬ (W.dlo ≤ a ∧ a < W.dhi)

/-- `n` bytes of `src` from `p` are those `off` before them. -/
def Eqs (src : List Byte) (p off n : Nat) : Prop := ∀ i, i < n → src.getD (p + i) 0 = src.getD (p + i - off) 0

/-- How far back a table entry points. -/
theorem dist {q r : Nat} (h : r ≤ q) (hq : q < 281474976710656) :
    (((q : Int) - (r : Int)) % 18446744073709551616).toNat &&& 65535 ≤ q ∧ (((q : Int) - (r : Int)) % 18446744073709551616).toNat &&& 65535 ≤ 65535 := by
  rw [and_ffff]; omega
theorem xor_ne {x y : Nat} (h : x ≠ y) : xor64 x y ≠ 0 := fun e => h (by
  unfold xor64 at e
  exact Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) e; simpa using this)
theorem join {m : Nat → Byte} {x y k : Nat} (h : ∀ j, j < k → m (x + j) = m (y + j)) (e : le m (x + k) 8 = le m (y + k) 8) :
    ∀ j, j < k + 8 → m (x + j) = m (y + j) := by
  intro j hj
  by_cases l : j < k
  · exact h j l
  · have := le_eq e (j - k) (by omega)
    rw [show x + k + (j - k) = x + j by omega, show y + k + (j - k) = y + j by omega] at this
    exact this

theorem getD_app {x y : List Byte} {i : Nat} : (x ++ y).getD i 0 = if i < x.length then x.getD i 0 else y.getD (i - x.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl

theorem put_out {m : Nat → Byte} {x w a : Nat} {v} (h : a < x ∨ x + w ≤ a) : put m x w v a = m a := by
  unfold put; exact ite_eq_right (by omega)
theorem put_in {m : Nat → Byte} {x w a : Nat} {v} (h : x ≤ a) (h' : a < x + w) : put m x w v a = v (a - x) := by
  unfold put; exact ite_eq_left ⟨h, h'⟩
/-- The bytes of a length, after the token: 255s, then one below. -/
def tail (n : Nat) : List Byte := List.replicate (n / 255) (b 255) ++ [b (n % 255)]
theorem tail_ge {n} (h : 255 ≤ n) : tail n = b 255 :: tail (n - 255) := by
  unfold tail; rw [show n / 255 = (n - 255) / 255 + 1 by omega, show n % 255 = (n - 255) % 255 by omega, List.replicate_succ, List.cons_append]
theorem tail_lt {n} (h : n < 255) : tail n = [b n] := by
  unfold tail; rw [show n / 255 = 0 by omega, show n % 255 = n by omega]; rfl
theorem tail_len {n} : (tail n).length = n / 255 + 1 := by simp [tail]
theorem ext_lt {n} (h : n < 15) : ext n = [] := by unfold ext; exact ite_eq_left h
theorem ext_ge {n} (h : 15 ≤ n) : ext n = tail (n - 15) := by unfold ext tail; exact ite_eq_right (by omega)
theorem byteOf0 (n : Nat) : byteOf n 0 = b n := by simp [byteOf, b]

theorem byteOf_ones {j : Nat} (h : j < 8) : byteOf 18446744073709551615 j = b 255 := by
  unfold byteOf b
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide
theorem tail_8 {n} (h : 2040 ≤ n) : tail n = List.replicate 8 (b 255) ++ tail (n - 2040) := by
  unfold tail
  rw [show n / 255 = 8 + (n - 2040) / 255 by omega, show n % 255 = (n - 2040) % 255 by omega, ← List.append_assoc, List.replicate_append_replicate]

/-- What follows the literals. -/
def rest (d n : Nat) : List Byte := b (d % 256) :: b (d / 256) :: ext n

/-! ### Literals -/
theorem piece_len {a n : Nat} (h : a + n ≤ src.length) : (piece src a n).length = n := Enc.piece_length h
theorem piece_getD {a n j : Nat} (h : j < n) : (piece src a n).getD j 0 = src.getD (a + j) 0 := by
  simp only [piece, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]; rw [ite_eq_left h]
theorem piece_add {a n k : Nat} : piece src a (n + k) = piece src a n ++ piece src (a + n) k := by
  simp only [piece]; rw [List.take_add, List.drop_drop]

theorem or_240 {x : Nat} (h : x < 16) : x ||| 240 = 15 * 16 + x := by
  revert x; decide
theorem shl4 {l : Nat} (h : l < 15) : shl64 l 4 = l * 16 := by
  unfold shl64; rw [show 4 % 64 = 4 from rfl, Nat.shiftLeft_eq]; omega
theorem or_16 {x l : Nat} (h : x < 16) : x ||| l * 16 = l * 16 + x := by
  rw [Nat.or_comm, Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt (i := 4) h l).symm

/-- Go's argument at `off(FP)`, the same on both architectures. FP is 80 above SP on amd64 and 88 on arm64. -/
def Arg.off : Arg → Nat
  | .dstBase => 0 | .dstLen => 8 | .srcBase => 24 | .srcLen => 32 | .table => 48 | .inUse => 56 | .si => 64 | .stop => 72 | .di => 80
  | .anchor => 88
theorem le_put_same {m : Nat → VG.Byte} {u a : Nat} (w : Nat) : le (put m a w (byteOf u)) a w = u % 256 ^ w := by
  have := le_byteOf u a w 0
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at this
  rw [← this]; exact le_congr fun j hj => by simp only [put]; rw [ite_eq_left (by omega)]
theorem le_put_ne {m : Nat → VG.Byte} {a b n w : Nat} {f} (h : a + n ≤ b ∨ b + w ≤ a) : le (put m b w f) a n = le m a n :=
  le_congr fun j hj => by simp only [put]; rw [ite_eq_right (by omega)]

theorem Arg.off_le (a : Arg) : a.off ≤ 88 := by cases a <;> decide
end Lz4.Fast
