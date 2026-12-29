import Lz4.Go.HCEncode
import Go2Lean.Proofs.Bits
/-! # `matchLength`, and the bytes that a load of 4 or 8 of them gives -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true
theorem tz_table : ∀ t, t < 64 → (Bits.deBruijn64tab.data[(((1#64 <<< t) * 285870213051353865#64) >>> 58).toNat]!).toNat = t := by decide +kernel
theorem and_neg {x : BitVec 64} (h : x ≠ 0#64) : x &&& -x = 1#64 <<< x.ctz.toNat := by
  have f := BitVec.getLsbD_true_ctz_of_ne_zero h
  rw [← BitVec.twoPow_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_neg, BitVec.getLsbD_twoPow]
  rcases Nat.lt_trichotomy i x.ctz.toNat with l | l | l
  · rw [BitVec.getLsbD_false_of_lt_ctz l]; rw [Bool.false_and, decide_eq_false (show ¬ x.ctz.toNat = i by omega), Bool.and_false]
  · subst l
    have n : ¬ ∃ j, j < x.ctz.toNat ∧ x.getLsbD j = true := fun ⟨j, a, b⟩ => by rw [BitVec.getLsbD_false_of_lt_ctz a] at b; cases b
    simp [f, n, hi]
  · have n : ∃ j, j < i ∧ x.getLsbD j = true := ⟨_, l, f⟩
    have z : decide (x.ctz.toNat = i) = false := decide_eq_false (by omega)
    rw [z, Bool.and_false]; cases x.getLsbD i <;> simp [n, hi]
theorem shr58 (y : UInt64) : (conv (y >>> 58) : Int64).toInt = (y.toBitVec >>> 58).toNat := by
  have e : (y >>> 58).toNat = (y.toBitVec >>> 58).toNat := by
    rw [UInt64.toNat_shiftRight, BitVec.toNat_ushiftRight]; rfl
  have l : (y.toBitVec >>> 58).toNat < 64 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := y.toBitVec.isLt; omega
  rw [← e] at l ⊢
  generalize (y >>> 58) = z at l ⊢
  show (Int64.ofInt z.toNat).toInt = _
  rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem tz_index {x : UInt64} (h : ¬ x = 0) : (conv (((x &&& -x) * 285870213051353865) >>> 58) : Int64).toInt = (((1#64 <<< x.toBitVec.ctz.toNat) * 285870213051353865#64) >>> 58).toNat := by
  have h : x.toBitVec ≠ 0#64 := fun e => h (UInt64.toBitVec_inj.1 e)
  rw [← and_neg h, shr58]; rfl
theorem tz_value {x : UInt64} (h : ¬ x = 0) : (conv Bits.deBruijn64tab.data[(conv (((x &&& -x) * 285870213051353865) >>> 58) : Int64).toInt.toNat]! : Int64).toInt = x.toBitVec.ctz.toNat := by
  have h' : x.toBitVec ≠ 0#64 := fun e => h (UInt64.toBitVec_inj.1 e)
  have l : x.toBitVec.ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.2 h'
  rw [tz_index h, Int.toNat_natCast, conv_uint8_int64, tz_table _ l]
theorem TrailingZeros64_low (x : UInt64) : ⦃ x ≠ 0 ⦄ Bits.TrailingZeros64 x ⦃ fun r => 0 ≤ r.toInt ∧ r.toInt < 64 ∧ ∀ i, i < r.toInt.toNat → x.toNat.testBit i = false ⦄ := by
  vcgen [Bits.TrailingZeros64]
  all_goals (try exact absurd ⟪x = 0⟫ ⟪_⟫)
  all_goals have h := ⟪¬ x = 0⟫
  all_goals have h' : x.toBitVec ≠ 0#64 := fun e => h (UInt64.toBitVec_inj.1 e)
  all_goals have l : x.toBitVec.ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.2 h'
  · rw [tz_index h]; omega
  · rw [tz_index h]
    have := (((1#64 <<< x.toBitVec.ctz.toNat) * 285870213051353865#64)).isLt
    show _ < ((64 : Nat) : Int)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · rw [tz_value h]; omega
  · rw [tz_value h]; omega
  · rename_i i hi
    rw [tz_value h, Int.toNat_natCast] at hi
    exact BitVec.getLsbD_false_of_lt_ctz hi
theorem le_cons (x : UInt8) (l : List UInt8) : Binary.leValue (x :: l) = x.toNat + 256 * Binary.leValue l := by
  rw [Binary.leValue, List.reverse_cons, Binary.beValue_append_single, Binary.leValue, Nat.mul_comm, Nat.add_comm]
theorem le_byte : ∀ (l : List UInt8) (k : Nat), k < l.length → Binary.leValue l / 256 ^ k % 256 = (l[k]!).toNat
  | x :: l, 0, _ => by have := x.toNat_lt; rw [le_cons, Nat.pow_zero, Nat.div_one]; show _ = x.toNat; omega
  | x :: l, k + 1, h => by
    have := x.toNat_lt
    have i := le_byte l k (by simpa using h)
    rw [le_cons, Nat.pow_succ, Nat.mul_comm (256 ^ k), ← Nat.div_div_eq_div_mul,
      show (x.toNat + 256 * Binary.leValue l) / 256 = Binary.leValue l by omega, i]; simp
/-- Byte `k` of a number loaded from `p`. -/
theorem load_byte {src a : Slice UInt8} {p n v k : Nat} (z : n ≤ a.data.size) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[p + k]!)
    (hv : v = Binary.valueOf false (a.data.toList.take n)) (hk : k < n) : (src.data[p + k]!).toNat = v / 256 ^ k % 256 := by
  rw [hv, show Binary.valueOf false (a.data.toList.take n) = Binary.leValue (a.data.toList.take n) from rfl, le_byte _ _ (by simp; omega), ← e k (by omega)]
  rw [getElem!_pos a.data k (by omega), getElem!_pos _ k (by simp; omega)]; simp
theorem same_byte {a b : UInt64} {r k : Nat} (h : ∀ i, i < r → (a ^^^ b).toNat.testBit i = false) (hk : 8 * k + 8 ≤ r) : a.toNat / 256 ^ k % 256 = b.toNat / 256 ^ k % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 256 ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul], show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases c : i < 8
  · have := h (i + 8 * k) (by omega)
    rw [UInt64.toNat_xor, Nat.testBit_xor] at this
    simp only [c, decide_true, Bool.true_and]
    generalize a.toNat.testBit _ = p at *; generalize b.toNat.testBit _ = q at *
    cases p <;> cases q <;> simp_all
  · simp [c]
/-- `a` is `src[p:]`, and `x` is loaded from it. -/
abbrev Loaded (src a : Slice UInt8) (p : Int64) (x : UInt64) : Prop :=
  ((a.data.size : Int) = src.len.toInt - p.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[p.toInt.toNat + k]!) ∧ x.toNat = Binary.valueOf false (a.data.toList.take 8)
section
variable {src a a' : Slice UInt8} {cand si sn ml t : Int64} {x y : UInt64}
/-- There are 8 bytes at `si + ml`, and at `cand + ml`. -/
theorem match_fits (c0 : 0 ≤ cand.toInt) (cs : cand.toInt ≤ si.toInt) (s : si.toInt < 281474976710624) (e : sn.toInt + 7 ≤ src.data.size) (z : (src.data.size : Int) < 281474976710624)
    (n : -14 ≤ sn.toInt) (m0 : 0 ≤ ml.toInt) (l : ml < sn - si) :
    (cand + ml).toInt = cand.toInt + ml.toInt ∧ (si + ml).toInt = si.toInt + ml.toInt ∧ (ml + 8).toInt = ml.toInt + 8 ∧ si.toInt + ml.toInt + 8 ≤ sn.toInt + 7 := by
  have c : (8 : Int64).toInt = 8 := rfl
  rw [lt64, sub64 (by omega) (by omega)] at l
  exact ⟨add64 (by omega) (by omega), add64 (by omega) (by omega), by rw [add64, c] <;> rw [c] <;> omega, by omega⟩
theorem equal_add {n : Nat} {r : Int64} (E : equal src cand si ml) (m0 : 0 ≤ ml.toInt) (c0 : 0 ≤ cand.toInt) (s0 : 0 ≤ si.toInt) (e1 : (cand + ml).toInt = cand.toInt + ml.toInt)
    (e2 : (si + ml).toInt = si.toInt + ml.toInt) (e3 : r.toInt = ml.toInt + n) (n8 : n ≤ 8) (z : si.toInt + ml.toInt + 8 ≤ src.data.size) (le : cand.toInt ≤ si.toInt)
    (A : Loaded src a (cand + ml) x) (B : Loaded src a' (si + ml) y) (h : ∀ i, i < 8 * n → (x ^^^ y).toNat.testBit i = false) : equal src cand si r := by
  intro k hk
  by_cases c : k < ml.toInt.toNat
  · exact E k c
  · have a1 := A.1.1; have b1 := B.1.1
    rw [len64] at a1 b1
    have ea := load_byte (n := 8) (k := k - ml.toInt.toNat) (by omega) A.1.2 A.2 (by omega)
    have eb := load_byte (n := 8) (k := k - ml.toInt.toNat) (by omega) B.1.2 B.2 (by omega)
    rw [← same_byte h (by omega), ← ea] at eb
    rw [show (cand + ml).toInt.toNat + (k - ml.toInt.toNat) = cand.toInt.toNat + k by omega, show (si + ml).toInt.toNat + (k - ml.toInt.toNat) = si.toInt.toNat + k by omega] at eb
    exact (UInt8.toNat_inj.1 eb).symm
theorem shr3 (h : t.toInt < 64) (h0 : 0 ≤ t.toInt) : (t >>> 3).toInt = (t.toInt.toNat / 8 : Nat) := by
  have e : (t >>> 3).toInt = t.toInt / 8 := by
    show (t.toBitVec.sshiftRight' ((3 : Int64).toBitVec.smod 64)).toInt = _
    rw [show (3 : Int64).toBitVec.smod 64 = 3#64 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  omega
theorem add_shr3 (m0 : 0 ≤ ml.toInt) (m1 : ml.toInt < 281474976710656) (h : t.toInt < 64) (h0 : 0 ≤ t.toInt) : (ml + t >>> 3).toInt = ml.toInt + (t.toInt.toNat / 8 : Nat) := by
  have R := shr3 h h0
  rw [add64, R] <;> rw [R] <;> omega
theorem low_bits (h : ∀ i, i < t.toInt.toNat → (x ^^^ y).toNat.testBit i = false) : ∀ i, i < 8 * (t.toInt.toNat / 8) → (x ^^^ y).toNat.testBit i = false := fun i hi => h i (by omega)
theorem no_bits (h : ¬ ¬ (x ^^^ y) = 0) (i : Nat) : (x ^^^ y).toNat.testBit i = false := by rw [Classical.not_not.1 h]; exact Nat.zero_testBit i
end
theorem matchLength.correct : matchLength.spec := by
  intro src cand si sn
  vcgen [matchLength, -Bits.TrailingZeros64.correct, TrailingZeros64_low]
  tidy
  tidy
  all_goals (try have F := match_fits (ml := ml) ⟪0 ≤ cand.toInt⟫ ⟪cand.toInt ≤ si.toInt⟫ ⟪_⟫ ⟪sn.toInt + 7 ≤ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
  all_goals (try with_reducible exact True.intro)
  all_goals (try (rw [len64] at *; omega))
  all_goals (try first
    | exact Int.le_refl 0
    | exact Or.inl rfl
    | exact fun k hk => absurd hk (Nat.not_lt_zero k)
    | omega
    | exact measure_down ⟪_⟫ (by dsimp only; omega))
  rotate_left 3
  · exact equal_add (n := 8) ⟪equal _ _ _ _⟫ ⟪_⟫ ⟪_⟫ (by omega) F.1 F.2.1 F.2.2.1 (by omega) (by omega) ⟪_⟫ ⟨⟨⟪_⟫, ⟪_⟫⟩, ⟪_⟫⟩ ⟨⟨⟪_⟫, ⟪_⟫⟩, ⟪_⟫⟩
        (fun i _ => no_bits ⟪¬ ¬ _⟫ i)
  all_goals
    have Q := add_shr3 (ml := ml) ⟪_⟫ (by omega) ⟪Int64.toInt _ < 64⟫ ⟪_⟫
  · omega
  · exact equal_add ⟪equal _ _ _ _⟫ ⟪_⟫ ⟪_⟫ (by omega) F.1 F.2.1 Q (by omega) (by omega) ⟪_⟫ ⟨⟨⟪_⟫, ⟪_⟫⟩, ⟪_⟫⟩ ⟨⟨⟪_⟫, ⟪_⟫⟩, ⟪_⟫⟩ (low_bits ⟪_⟫)
  · omega
go_spec matchLength.correct
end internal.lz4block
