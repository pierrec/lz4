import Lz4.Go.Bridge
import Lz4.Go.Int
import Lz4.XXH32.Stream
import internal.xxh32.xxh32_gen
/-! # The Go code around the checksum's assembly

`internal.xxh32.xxh32_gen` is what go2lean makes of the Go files, on each run of `check.py`. -/
open Go2Lean Std.WP
open Fmt.XXH32
open Bridge (bytes bytes_len)
open internal.lz4block (add64 sub64 lt64 le64 zero64 len64 cast_nat)
open Lz4.Block (Byte)
namespace internal.xxh32
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

/-! ### Words and rotations -/
theorem word_le : ∀ l : List UInt8, l.length ≤ 4 → (word (l.map (·.toBitVec))).toNat = Binary.leValue l
  | [], _ => rfl
  | a :: l, h => by
    have h : l.length + 1 ≤ 4 := h
    have ih := word_le l (by omega)
    have lt : Binary.leValue l < 256 ^ l.length := Binary.valueOf_lt false l
    have lt : Binary.leValue l < 2 ^ 24 := Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show l.length ≤ 3 by omega)) (by decide))
    have e : Binary.leValue (a :: l) = Binary.leValue l * 256 + a.toNat := by simp [Binary.leValue, Binary.beValue]
    have := a.toNat_lt
    rw [e, List.map_cons, show word (a.toBitVec :: l.map (·.toBitVec)) = word (l.map (·.toBitVec)) <<< 8 ||| a.toBitVec.setWidth 32 from rfl,
      BitVec.toNat_or, BitVec.toNat_shiftLeft, ih, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      show a.toBitVec.toNat = a.toNat from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    exact (Nat.two_pow_add_eq_or_of_lt this _).symm
theorem word_of_le {a : Slice UInt8} {x : UInt32} (h : x.toNat = Binary.valueOf false (a.data.toList.take 4)) : x.toBitVec = word ((bytes a).take 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [bytes, ← List.map_take, word_le _ (by rw [List.length_take]; omega)]; exact h

macro "rol" f:ident : tactic => `(tactic| (vcgen [$f:ident]; simp [BitVec.rotateLeft, BitVec.rotateLeftAux]))
@[spec] theorem rol1_spec (u : UInt32) : ⦃ True ⦄ rol1 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 1 ⦄ := by rol rol1
@[spec] theorem rol7_spec (u : UInt32) : ⦃ True ⦄ rol7 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 7 ⦄ := by rol rol7
@[spec] theorem rol11_spec (u : UInt32) : ⦃ True ⦄ rol11 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 11 ⦄ := by rol rol11
@[spec] theorem rol12_spec (u : UInt32) : ⦃ True ⦄ rol12 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 12 ⦄ := by rol rol12
@[spec] theorem rol17_spec (u : UInt32) : ⦃ True ⦄ rol17 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 17 ⦄ := by rol rol17
@[spec] theorem rol18_spec (u : UInt32) : ⦃ True ⦄ rol18 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 18 ⦄ := by rol rol18

/-! ### `Sum32` -/
theorem tail_word {l : List Byte} {p : Nat} (h : p + 4 ≤ l.length) (x : BitVec 32) :
    tail x (l.drop p) = tail ((x + word ((l.drop p).take 4) * p3).rotateLeft 17 * p4) (l.drop (p + 4)) := by
  rw [← List.drop_drop]
  have : 4 ≤ (l.drop p).length := by rw [List.length_drop]; omega
  match l.drop p, this with
  | _ :: _ :: _ :: _ :: _, _ => rfl
theorem tail_byte {l : List Byte} {p : Nat} (h : p < l.length) (h' : l.length < p + 4) (x : BitVec 32) :
    tail x (l.drop p) = tail ((x + (l.getD p 0).setWidth 32 * p5).rotateLeft 11 * p1) (l.drop (p + 1)) := by
  rw [← List.drop_drop, List.getD_eq_getElem?_getD, show l[p]? = (l.drop p)[0]? by simp]
  have h1 : 1 ≤ (l.drop p).length := by rw [List.length_drop]; omega
  have h2 : (l.drop p).length ≤ 3 := by rw [List.length_drop]; omega
  match l.drop p, h1, h2 with
  | [a], _, _ | [a, _], _, _ | [a, _, _], _, _ => simp [tail, Lz4.XXH32.word_byte]

/-- The numbers of `v`. -/
abbrev lanes (x : XXHZero) : List (BitVec 32) := x.v.data.toList.map (·.toBitVec)
variable {x : XXHZero} {data : Slice UInt8}
theorem nums (h : holds (some x) data) : x.v.data.size = 4 ∧ x.buf.data.size = 16 ∧ 0 ≤ x.bufused.toInt ∧ x.bufused.toInt < 16 := by
  have H : Holds .. := h.2
  have := H.sizes; have := Lz4.XXH32.used_lt H
  simp only [Option.getD_some, List.length_map, Array.length_toList, bytes_len] at *
  exact ⟨this.1, this.2, by omega⟩
theorem at_get (v : Slice UInt32) (i : Nat) : v.data[i]!.toBitVec = (v.data.toList.map (·.toBitVec)).getD i 0 := by
  by_cases h : i < v.data.size
  · simp [h]
  · simp [h]; rfl
theorem lane_at (x : XXHZero) : lanesOf (lanes x) = ⟨x.v.data[0]!.toBitVec, x.v.data[1]!.toBitVec, x.v.data[2]!.toBitVec, x.v.data[3]!.toBitVec⟩ := by
  simp only [at_get]; rfl
theorem conv_len (n : UInt64) : (conv n : UInt32).toBitVec = BitVec.ofNat 32 n.toNat := by
  show (UInt32.ofInt n.toNat).toBitVec = _
  apply BitVec.eq_of_toNat_eq; simp [UInt32.ofInt]; omega

theorem conv_byte (y : UInt8) : (conv y : UInt32).toBitVec = y.toBitVec.setWidth 32 := by
  show (UInt32.ofInt y.toNat).toBitVec = _
  apply BitVec.eq_of_toNat_eq; have := y.toNat_lt; simp [UInt32.ofInt]; omega

theorem mixes_long {x : XXHZero} {a b c d : UInt32} (l : 16 ≤ x.totalLen) (ea : a.toBitVec = x.v.data[(Int64.toInt 0).toNat]!.toBitVec.rotateLeft 1)
    (eb : b.toBitVec = x.v.data[(Int64.toInt 1).toNat]!.toBitVec.rotateLeft 7) (ec : c.toBitVec = x.v.data[(Int64.toInt 2).toNat]!.toBitVec.rotateLeft 12)
    (ed : d.toBitVec = x.v.data[(Int64.toInt 3).toNat]!.toBitVec.rotateLeft 18) : mixes (some x) 0 (conv x.totalLen + (a + b + c + d)) := by
  have e : (conv x.totalLen + (a + b + c + d) : UInt32).toBitVec = BitVec.ofNat 32 x.totalLen.toNat + merge (lanesOf (lanes x)) := by
    rw [lane_at]; simp only [UInt32.toBitVec_add, conv_len, ea, eb, ec, ed]; rfl
  intro data ⟨_, H⟩
  have c : 16 ≤ x.totalLen.toNat := UInt64.le_iff_toNat_le.1 l
  have t := H.total; have u := H.used; have b := H.buf; have l := H.lanes
  simp only [Option.getD_some] at *
  rw [t] at c e
  have l := l (fun q => by rw [q] at c; simp at c)
  rw [show (0 : Int64).toInt.toNat = 0 from rfl, List.drop_zero, u, Int.toNat_natCast, b, e, l]
  unfold Fmt.xxh32; rw [ite_eq_right (by omega), BitVec.add_comm]
theorem mixes_short {x : XXHZero} (c : ¬ 16 ≤ x.totalLen) : mixes (some x) 0 (conv x.totalLen + 374761393) := by
  have e : (conv x.totalLen + 374761393 : UInt32).toBitVec = BitVec.ofNat 32 x.totalLen.toNat + p5 := by rw [UInt32.toBitVec_add, conv_len]; rfl
  intro data ⟨_, H⟩
  have c : ¬ 16 ≤ x.totalLen.toNat := fun q => c (UInt64.le_iff_toNat_le.2 q)
  have t := H.total; have u := H.used; have b := H.buf
  simp only [Option.getD_some] at *
  rw [t] at c e
  rw [Lz4.XXH32.stripes_short (by omega)] at b
  rw [show (0 : Int64).toInt.toNat = 0 from rfl, List.drop_zero, u, Int.toNat_natCast, b, e]
  unfold Fmt.xxh32; rw [ite_eq_left (by omega), BitVec.add_comm]
section
variable {x : XXHZero} {p p' : Int64} {h h' r w : UInt32} {a : Slice UInt8}
theorem mixes_word (H : held (some x)) (m : mixes (some x) p h) (p0 : 0 ≤ p.toInt) (l : p.toInt + 4 ≤ x.bufused.toInt) (q : p'.toInt = p.toInt + 4)
    (z : (a.data.size : Int) = p'.toInt - p.toInt) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = x.buf.data[p.toInt.toNat + k]!)
    (hw : w.toNat = Binary.valueOf false (a.data.toList.take 4)) (hr : r.toBitVec = (h + w * 3266489917).toBitVec.rotateLeft 17) : mixes (some x) p' (r * 668265263) := by
  have he : (r * 668265263).toBitVec = (h.toBitVec + w.toBitVec * p3).rotateLeft 17 * p4 := by rw [UInt32.toBitVec_mul, hr]; rfl
  have ⟨_, H⟩ := H
  have N := nums H
  intro data D
  rw [← m data D, Option.getD_some, he, q, show (p.toInt + 4).toNat = p.toInt.toNat + 4 by omega]
  suffices E : (((bytes x.buf).take x.bufused.toInt.toNat).drop p.toInt.toNat).take 4 = (bytes a).take 4 by
    rw [tail_word (p := p.toInt.toNat) (by rw [List.length_take, bytes_len]; omega), word_of_le hw, E]
  apply List.ext_getElem?; intro i
  by_cases c : i < 4
  · have := e i (by omega)
    rw [List.getElem?_take_of_lt c, List.getElem?_take_of_lt c, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
    simp only [bytes, List.getElem?_map, Array.getElem?_toList]
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at this
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at this ⊢
    simpa using (congrArg UInt8.toBitVec (by simpa using this)).symm
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
theorem mixes_byte (H : held (some x)) (m : mixes (some x) p h) (p0 : 0 ≤ p.toInt) (l : p.toInt < x.bufused.toInt) (l' : x.bufused.toInt < p.toInt + 4) (q : p'.toInt = p.toInt + 1)
    (hr : r.toBitVec = (h + conv x.buf.data[p.toInt.toNat]! * 374761393).toBitVec.rotateLeft 11) : mixes (some x) p' (r * 2654435761) := by
  have he : (r * 2654435761).toBitVec = (h.toBitVec + (x.buf.data[p.toInt.toNat]!.toBitVec).setWidth 32 * p5).rotateLeft 11 * p1 := by
    rw [UInt32.toBitVec_mul, hr, UInt32.toBitVec_add, UInt32.toBitVec_mul, conv_byte]; rfl
  have ⟨_, H⟩ := H
  have N := nums H
  intro data D
  have L : ((bytes x.buf).take x.bufused.toInt.toNat).length = x.bufused.toInt.toNat := by rw [List.length_take, bytes_len]; omega
  rw [← m data D, Option.getD_some, he, q, show (p.toInt + 1).toNat = p.toInt.toNat + 1 by omega]
  suffices E : ((bytes x.buf).take x.bufused.toInt.toNat).getD p.toInt.toNat 0 = x.buf.data[p.toInt.toNat]!.toBitVec by
    rw [tail_byte (p := p.toInt.toNat) (by omega) (by omega), E]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega)]
  simp only [bytes, List.getElem?_map, Array.getElem?_toList]
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
/-- After the last byte. -/
theorem mixes_end {a b : UInt32} (H : held (some x)) (m : mixes (some x) p h) (l : p.toInt = x.bufused.toInt) (e1 : a = (h ^^^ h >>> 15) * 2246822519)
    (e2 : b = (a ^^^ a >>> 13) * 3266489917) : sums (some x) (b ^^^ b >>> 16) := by
  have ⟨_, H⟩ := H
  have N := nums H
  have e : (b ^^^ b >>> 16).toBitVec = avalanche h.toBitVec := by
    rw [e2, e1]; simp only [UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, UInt32.toBitVec_mul]; rfl
  intro data D
  rw [← m data D, Option.getD_some, l, List.drop_of_length_le (by rw [List.length_take]; omega), show (b ^^^ b >>> 16).toNat = (b ^^^ b >>> 16).toBitVec.toNat from rfl, e]; rfl
end

macro "used" : tactic => `(tactic| (
  all_goals go_zeta
  all_goals (try simp only [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and, Variant.evalsTo_ofMeasure, Assertion.NondetFun.evalsTo_pure, Variant.evalsBelow_ofMeasure_nat, Lean.Order.CompleteLattice.ofProp_prop_eq,
    reduceCtorEq, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true, Option.getD_some, Slice.size, cast_nat] at *)
  all_goals (repeat' with_reducible apply And.intro)
  all_goals (try intros)
  all_goals go_split_ands
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals (try subst_vars)
  all_goals (try dsimp only at *)))

theorem XXHZero.Sum32.correct : XXHZero.Sum32.spec := by
  intro xxh
  rcases xxh with _ | x
  · vcgen [XXHZero.Sum32]; all_goals exact absurd rfl ⟪held none⟫.choose_spec.1
  vcgen [XXHZero.Sum32]
  used
  all_goals (try exact Option.some_ne_none _)
  all_goals (have K := ⟪held (some _)⟫; obtain ⟨_, K1⟩ := K; have N := nums K1; clear K1)
  all_goals (try decide)
  all_goals (try with_reducible assumption)
  all_goals (try simp only [le64, lt64] at *)
  all_goals have c0 : (0 : Int64).toInt = 0 := rfl
  all_goals have c1 : (1 : Int64).toInt = 1 := rfl
  all_goals have c2 : (2 : Int64).toInt = 2 := rfl
  all_goals have c3 : (3 : Int64).toInt = 3 := rfl
  all_goals have c4 : (4 : Int64).toInt = 4 := rfl
  all_goals have B := sub64 (a := x.bufused) (b := 4) (by omega) (by omega)
  all_goals (try have P1 := add64 (a := ‹Int64›) (b := 1) (by omega) (by omega))
  all_goals (try have P4 := add64 (a := ‹Int64›) (b := 4) (by omega) (by omega))
  all_goals (try omega)
  all_goals (try with_reducible exact mixes_long ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible exact mixes_short ⟪_⟫)
  all_goals (try with_reducible exact mixes_end ⟪held _⟫ ⟪mixes _ ‹Int64› _⟫ (by omega) rfl rfl)
  all_goals (try with_reducible exact mixes_byte ⟪held _⟫ ⟪mixes _ ‹Int64› _⟫ (by omega) (by omega) (by omega) (by omega) ⟪_⟫)
  all_goals with_reducible exact mixes_word ⟪held _⟫ ⟪mixes _ ‹Int64› _⟫ (by omega) (by omega) (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫
go_spec XXHZero.Sum32.correct

/-! ### `Sum` -/
theorem conv_0 (u : UInt32) : (conv u : UInt8).toBitVec = Fmt.b u.toNat := by
  show (UInt8.ofInt (u.toNat : Int)).toBitVec = _
  apply BitVec.eq_of_toNat_eq; simp [UInt8.ofInt, Fmt.b]; omega
theorem conv_8 (u : UInt32) : (conv (u >>> 8) : UInt8).toBitVec = Fmt.b (u.toNat / 256) := by
  rw [conv_0, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
theorem conv_16 (u : UInt32) : (conv (u >>> 16) : UInt8).toBitVec = Fmt.b (u.toNat / 256 / 256) := by
  rw [conv_0, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]; rfl
theorem conv_24 (u : UInt32) : (conv (u >>> 24) : UInt8).toBitVec = Fmt.b (u.toNat / 256 / 256 / 256) := by
  rw [conv_0, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
theorem bytes_push {a r : Slice UInt8} {y : UInt8} (z : r.data.size = a.data.size + 1) (h : ∀ k : Nat, r.data[k]! = if k = a.data.size then y else a.data[k]!) :
    bytes r = bytes a ++ [y.toBitVec] := by
  apply List.ext_getElem
  · rw [bytes_len, List.length_append, bytes_len, z]; rfl
  · intro k h1 h2
    rw [bytes_len] at h1
    have := h k
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at this
    simp only [bytes, List.getElem_append, List.getElem_map, Array.getElem_toList, List.length_map, Array.length_toList, this]
    split
    · next c => rw [dite_eq_right (by omega)]; simp
    · next c => rw [dite_eq_left (by omega), Array.getElem?_eq_getElem (by omega)]; rfl
theorem XXHZero.Sum.correct : XXHZero.Sum.spec := by
  intro x b
  vcgen [XXHZero.Sum]
  used
  all_goals (try exact ⟪heldValue _⟫)
  all_goals (try omega)
  intro data D
  have q := ⟪sums _ _⟫ data D
  rw [bytes_push ⟪_⟫ ⟪_⟫, bytes_push ⟪_⟫ ⟪_⟫, bytes_push ⟪_⟫ ⟪_⟫, bytes_push ⟪_⟫ ⟪_⟫, conv_0, conv_8, conv_16, conv_24, q]
  simp [Fmt.le]
go_spec XXHZero.Sum.correct

/-! ### `Reset` -/
theorem zero_lanes : start = ⟨606290984, 2246822519, 0, 1640531535⟩ := by simp only [start, p1, p2]; congr 1
/-- With no data, the numbers in `v` do not matter. -/
theorem fresh_of (z : sized (some x)) (t : x.totalLen = 0) (u : x.bufused = 0) : fresh (some x) := by
  refine ⟨Option.some_ne_none _, ?_⟩
  have := z.2.1; have := z.2.2
  simp only [Option.getD_some] at *
  rw [t, u]
  exact Lz4.XXH32.holds_nil (by simpa using ‹x.v.data.size = 4›) (by rw [bytes_len]; assumption)
theorem XXHZero.zero : fresh (some {}) :=
  fresh_of ⟨Option.some_ne_none _, Slice.ofList_replicate_data_size _ _ (by decide), Slice.ofList_replicate_data_size _ _ (by decide)⟩ rfl rfl
/-- What `Write` needs of it. -/
theorem reset (xxh : Option XXHZero) : ⦃ sized xxh ⦄ XXHZero.Reset xxh ⦃ fun r => ∃ y, r = some y ∧ fresh (some y) ∧ lanesOf (lanes y) = start ⦄ := by
  rcases xxh with _ | x
  · vcgen [XXHZero.Reset]; all_goals exact absurd rfl ⟪sized none⟫.1
  vcgen [XXHZero.Reset]
  used
  all_goals (try exact Option.some_ne_none _)
  all_goals (have Z := ⟪sized _⟫; obtain ⟨_, Z1, Z2⟩ := Z; dsimp only [Option.getD_some] at Z1 Z2)
  all_goals (try decide)
  all_goals have c1 : (1 : Int64).toInt = 1 := rfl
  all_goals have c2 : (2 : Int64).toInt = 2 := rfl
  all_goals have c3 : (3 : Int64).toInt = 3 := rfl
  all_goals (try (rw [zero64]; omega))
  all_goals (try omega)
  refine ⟨_, rfl, fresh_of ⟨Option.some_ne_none _, by dsimp only [Option.getD_some]; omega, by dsimp only [Option.getD_some]; omega⟩ rfl rfl, ?_⟩
  have h0 := ⟪∀ k : Nat, _ = if k = (Int64.toInt 0).toNat then _ else _⟫
  have h1 := ⟪∀ k : Nat, _ = if k = (Int64.toInt 1).toNat then _ else _⟫
  have h2 := ⟪∀ k : Nat, _ = if k = (Int64.toInt 2).toNat then _ else _⟫
  have h3 := ⟪∀ k : Nat, _ = if k = (Int64.toInt 3).toNat then _ else _⟫
  rw [zero_lanes, lane_at]
  dsimp only
  rw [h3 0, h3 1, h3 2, h3 3, h2 0, h2 1, h2 2, h1 0, h1 1, h0 0]; rfl
theorem XXHZero.Reset.correct : XXHZero.Reset.spec := by
  intro xxh
  vcgen [reset]
  obtain ⟨y, rfl, h, _⟩ := ⟪∃ y, _⟫
  exact h

/-! ### Slices as lists -/
section
variable {a b s t : Slice UInt8} {n : Nat}
theorem bytes_getD (s : Slice UInt8) (k : Nat) : (bytes s).getD k 0 = s.data[k]!.toBitVec := by
  by_cases h : k < s.data.size
  · simp [bytes, h]
  · simp [bytes, h]; rfl
theorem bytes_eq {l : List Byte} (z : a.data.size = l.length) (h : ∀ k, k < l.length → a.data[k]!.toBitVec = l.getD k 0) : bytes a = l := by
  apply List.ext_getElem (by rw [bytes_len, z])
  intro k h1 h2
  have := h k h2
  rw [← bytes_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  exact this
/-- `a := s[n:]`. -/
theorem bytes_cut (z : a.data.size + n = s.data.size) (h : ∀ k : Nat, k < a.data.size → a.data[k]! = s.data[n + k]!) : bytes a = (bytes s).drop n := by
  refine bytes_eq (by rw [List.length_drop, bytes_len]; omega) fun k hk => ?_
  rw [List.length_drop, bytes_len] at hk
  rw [h k (by omega), ← bytes_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
/-- `copy(a, s)` makes `a` into `b`. -/
theorem bytes_copy (z : b.data.size = a.data.size) (h : ∀ k : Nat, k < a.data.size → b.data[k]! = if k < s.data.size then s.data[k]! else a.data[k]!)
    (l : n ≤ a.data.size) (l' : n ≤ s.data.size) : (bytes b).take n = (bytes s).take n := by
  apply List.ext_getElem?; intro k
  by_cases c : k < n
  · have := h k (by omega)
    rw [ite_eq_left (by omega)] at this
    have := congrArg UInt8.toBitVec this
    rw [← bytes_getD, ← bytes_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bytes_len]; omega),
      List.getElem?_eq_getElem (by rw [bytes_len]; omega)] at this
    rw [List.getElem?_take_of_lt c, List.getElem?_take_of_lt c, List.getElem?_eq_getElem (by rw [bytes_len]; omega), List.getElem?_eq_getElem (by rw [bytes_len]; omega)]
    exact congrArg some this
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
theorem take_over {l m : List Byte} (h : l.length = n) (k : Nat) : (l ++ m).take (n + k) = l ++ m.take k := by
  subst h; rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
theorem drop_over {l m : List Byte} (k : Nat) : (l ++ m).drop (l.length + k) = m.drop k := by rw [← List.drop_drop, List.drop_left]
/-- `s[len(s)-len(s)%16:]` is what is left after all stripes. -/
theorem cut16 (s : Slice UInt8) : (s.len - s.len % 16).toInt = s.data.size - (s.data.size % 16 : Nat) := by
  have m : (s.len % 16).toInt = (s.data.size % 16 : Nat) := by
    rw [Int64.toInt_mod, len64, show (16 : Int64).toInt = 16 from rfl, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have := s.size_lt
  rw [sub64, len64, m] <;> rw [len64, m] <;> omega
/-- `a` is `s` with `b` from `n` on. -/
theorem bytes_splice (z : a.data.size = s.data.size) (l : n + b.data.size = s.data.size)
    (h : ∀ k : Nat, a.data[k]! = if n ≤ k ∧ k < s.data.size then b.data[k - n]! else s.data[k]!) : bytes a = (bytes s).take n ++ bytes b := by
  refine bytes_eq (by rw [List.length_append, List.length_take, bytes_len, bytes_len]; omega) fun k hk => ?_
  rw [List.length_append, List.length_take, bytes_len, bytes_len] at hk
  rw [h k, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_take, bytes_len]
  by_cases c : k < n
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_take_of_lt c, ← List.getD_eq_getElem?_getD, bytes_getD]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ← List.getD_eq_getElem?_getD, bytes_getD, show min n s.data.size = n by omega]
end

/-! ### `Write` -/
section
variable {x y : XXHZero} {input : Slice UInt8}
/-- `y` is `x`, after `Reset` if there is no data in it yet. -/
def Goes (x y : XXHZero) : Prop := ∀ data, holds (some x) data → holds (some y) data ∧ Lz4.XXH32.Ready (lanes y) (bytes data)
theorem goes_reset (t : x.totalLen = 0) (f : fresh (some y)) (l : lanesOf (lanes y) = start) : Goes x y := by
  intro data H
  have e : bytes data = [] := List.length_eq_zero_iff.1 (by rw [← H.2.total, Option.getD_some, t]; rfl)
  have f : holds (some y) default := f
  have e' : bytes (default : Slice UInt8) = [] := rfl
  refine ⟨⟨f.1, by rw [e, ← e']; exact f.2⟩, ?_⟩
  rw [e]; exact l
theorem goes_same (t : ¬ x.totalLen = 0) : Goes x x :=
  fun _ H => ⟨H, Lz4.XXH32.ready_of H.2 fun e => t (UInt64.toNat_inj.1 e)⟩
theorem goes_nums (H : held (some x)) (G : Goes x y) : y.v.data.size = 4 ∧ y.buf.data.size = 16 ∧ 0 ≤ y.bufused.toInt ∧ y.bufused.toInt < 16 :=
  nums (G _ H.choose_spec).1
theorem conv_u64 (s : Slice UInt8) : (conv s.len : UInt64).toNat = s.data.size := by
  show (UInt64.ofInt s.len.toInt).toNat = _
  have := s.size_lt
  rw [len64]; simp [UInt64.ofInt]; omega
theorem adds_of {v' : Slice UInt32} {b' : Slice UInt8} {u' : Int64} (G : Goes x y)
    (h : ∀ data, Holds (lanes y) y.totalLen.toNat (bytes y.buf) y.bufused.toInt data → Lz4.XXH32.Ready (lanes y) data →
      Holds (v'.data.toList.map (·.toBitVec)) (y.totalLen.toNat + (bytes input).length) (bytes b') u'.toInt (data ++ bytes input)) :
    adds (some x) (some { v := v', totalLen := y.totalLen + conv input.len, buf := b', bufused := u' }) input := by
  intro data all H e
  obtain ⟨⟨_, H⟩, R⟩ := G data H
  have := h _ H R
  refine ⟨Option.some_ne_none _, ?_⟩
  rw [e]
  have l := congrArg List.length e
  have t := H.total
  have := all.size_lt
  rw [List.length_append, bytes_len, bytes_len, bytes_len] at l
  rw [Option.getD_some, bytes_len] at t
  simp only [Option.getD_some]
  rw [show (y.totalLen + conv input.len).toNat = y.totalLen.toNat + (bytes input).length by rw [UInt64.toNat_add, conv_u64, bytes_len]; omega]
  assumption
/-- `input` does not fill `buf`. -/
theorem add_few {p b a : Slice UInt8} (H : held (some x)) (G : Goes x y) (h : input.len < 16 - y.bufused) (pz : (p.data.size : Int) = Int64.toInt y.buf.len - y.bufused.toInt)
    (bz : b.data.size = p.data.size) (bv : ∀ k : Nat, k < p.data.size → b.data[k]! = if k < input.data.size then input.data[k]! else p.data[k]!)
    (az : a.data.size = y.buf.data.size)
    (av : ∀ k : Nat, a.data[k]! = if y.bufused.toInt.toNat ≤ k ∧ k < (Int64.toInt y.buf.len).toNat then b.data[k - y.bufused.toInt.toNat]! else y.buf.data[k]!) :
    adds (some x) (some { v := y.v, totalLen := y.totalLen + conv input.len, buf := a, bufused := y.bufused + input.len }) input := by
  have ⟨_, N2, N3, N4⟩ := goes_nums H G
  have c16 : (16 : Int64).toInt = 16 := rfl
  have S := sub64 (a := 16) (b := y.bufused) (by omega) (by omega)
  have h := lt64.1 h
  rw [len64] at pz av h
  rw [Int.toNat_natCast] at av
  refine adds_of G fun data D R => ?_
  rw [add64 (by rw [len64]; omega) (by rw [len64]; omega), len64, ← bytes_len input]
  refine Lz4.XXH32.holds_few D R (by rw [bytes_len]; omega) (by rw [bytes_len]; omega) ?_
  have L : ((bytes y.buf).take y.bufused.toInt.toNat).length = y.bufused.toInt.toNat := by rw [List.length_take, bytes_len]; omega
  rw [bytes_splice az (by omega) av, take_over L, bytes_len input,
    bytes_copy bz bv (by omega) (Nat.le_refl _), List.take_of_length_le (l := bytes input) (by rw [bytes_len]; exact Nat.le_refl _)]
/-- `update` takes `r`, which ends with `i`, and the end of `i` goes to `buf`. -/
theorem add_many {r : List Byte} {a e i t : Slice UInt8} {v' : Option (Slice UInt32)} {u' : Int64} (G : Goes x y) (hr : r = (bytes y.buf).take y.bufused.toInt.toNat ++ bytes input)
    (hv : (v'.getD default).data.size = 4) (U : lanesOf ((v'.getD default).data.toList.map (·.toBitVec)) = (stripes r.length (lanesOf (lanes y)) r).1)
    (l : r.length % 16 = i.data.size % 16) (d : r.drop (r.length - r.length % 16) = (bytes i).drop (i.data.size - i.data.size % 16)) (a16 : a.data.size = 16)
    (tz : (t.data.size : Int) = Int64.toInt i.len - (i.len - i.len % 16).toInt) (tv : ∀ k : Nat, k < t.data.size → t.data[k]! = i.data[(i.len - i.len % 16).toInt.toNat + k]!)
    (ez : e.data.size = a.data.size) (ev : ∀ k : Nat, k < a.data.size → e.data[k]! = if k < t.data.size then t.data[k]! else a.data[k]!)
    (hu : u'.toInt = ((min a.data.size t.data.size : Nat) : Int)) :
    adds (some x) (some { v := v'.getD default, totalLen := y.totalLen + conv input.len, buf := e, bufused := u' }) input := by
  have c := cut16 i
  rw [c, len64] at tz
  rw [c, show ((i.data.size : Int) - (i.data.size % 16 : Nat)).toNat = i.data.size - i.data.size % 16 by omega] at tv
  have T := bytes_cut (by omega) tv
  have Z : t.data.size = i.data.size % 16 := by omega
  refine adds_of G fun data D R => ?_
  rw [hu, show min a.data.size t.data.size = r.length % 16 by omega]
  refine Lz4.XXH32.holds_many D R hr (by simpa using hv) U (by rw [bytes_len]; omega) ?_
  rw [d, ← T, l, ← Z, bytes_copy ez ev (by omega) (Nat.le_refl _), List.take_of_length_le (by rw [bytes_len]; omega)]
/-- `buf` has some data, and `input` fills it. -/
theorem add_buf {p b a i t e : Slice UInt8} {c u' : Int64} {v' : Option (Slice UInt32)} (H : held (some x)) (G : Goes x y) (h : ¬ input.len < 16 - y.bufused)
    (pz : (p.data.size : Int) = Int64.toInt y.buf.len - y.bufused.toInt)
    (bz : b.data.size = p.data.size) (bv : ∀ k : Nat, k < p.data.size → b.data[k]! = if k < input.data.size then input.data[k]! else p.data[k]!)
    (hc : c.toInt = ((min p.data.size input.data.size : Nat) : Int)) (az : a.data.size = y.buf.data.size)
    (av : ∀ k : Nat, a.data[k]! = if y.bufused.toInt.toNat ≤ k ∧ k < (Int64.toInt y.buf.len).toNat then b.data[k - y.bufused.toInt.toNat]! else y.buf.data[k]!)
    (iz : (i.data.size : Int) = Int64.toInt input.len - c.toInt) (iv : ∀ k : Nat, k < i.data.size → i.data[k]! = input.data[c.toInt.toNat + k]!)
    (U : updated (some y.v) (some a) i v')
    (tz : (t.data.size : Int) = Int64.toInt i.len - (i.len - i.len % 16).toInt) (tv : ∀ k : Nat, k < t.data.size → t.data[k]! = i.data[(i.len - i.len % 16).toInt.toNat + k]!)
    (ez : e.data.size = a.data.size) (ev : ∀ k : Nat, k < a.data.size → e.data[k]! = if k < t.data.size then t.data[k]! else a.data[k]!)
    (hu : u'.toInt = ((min a.data.size t.data.size : Nat) : Int)) :
    adds (some x) (some { v := v'.getD default, totalLen := y.totalLen + conv input.len, buf := e, bufused := u' }) input := by
  have ⟨_, N2, N3, N4⟩ := goes_nums H G
  have c16 : (16 : Int64).toInt = 16 := rfl
  have S := sub64 (a := 16) (b := y.bufused) (by omega) (by omega)
  have h := mt lt64.2 h
  rw [len64] at pz av h iz
  rw [Int.toNat_natCast] at av
  have A := bytes_splice az (by omega) av
  have B := bytes_copy (n := p.data.size) bz bv (Nat.le_refl _) (by omega)
  rw [List.take_of_length_le (by rw [bytes_len]; omega)] at B
  have I := bytes_cut (by omega) iv
  have L : (bytes a).length = 16 := by rw [bytes_len]; omega
  refine add_many (r := bytes a ++ bytes i) G ?_ U.2.1 U.2.2 ?_ ?_ (by omega) tz tv ez ev hu
  · rw [A, B, I, List.append_assoc, show c.toInt.toNat = p.data.size by omega, List.take_append_drop]
  · rw [List.length_append, L, bytes_len]; omega
  · rw [List.length_append, L, bytes_len, show 16 + i.data.size - (16 + i.data.size) % 16 = (bytes a).length + (i.data.size - i.data.size % 16) by omega, drop_over]
/-- `buf` has none. -/
theorem add_nil {t e : Slice UInt8} {u' : Int64} {v' : Option (Slice UInt32)} (H : held (some x)) (G : Goes x y) (h : ¬ ¬ y.bufused = 0)
    (U : updated (some y.v) none input v')
    (tz : (t.data.size : Int) = Int64.toInt input.len - (input.len - input.len % 16).toInt)
    (tv : ∀ k : Nat, k < t.data.size → t.data[k]! = input.data[(input.len - input.len % 16).toInt.toNat + k]!)
    (ez : e.data.size = y.buf.data.size) (ev : ∀ k : Nat, k < y.buf.data.size → e.data[k]! = if k < t.data.size then t.data[k]! else y.buf.data[k]!)
    (hu : u'.toInt = ((min y.buf.data.size t.data.size : Nat) : Int)) :
    adds (some x) (some { v := v'.getD default, totalLen := y.totalLen + conv input.len, buf := e, bufused := u' }) input := by
  have ⟨_, N2, _, _⟩ := goes_nums H G
  refine add_many (r := bytes input) G ?_ U.2.1 U.2.2 (by rw [bytes_len]) (by rw [bytes_len]) N2 tz tv ez ev hu
  rw [Classical.not_not.1 h]; rfl
end

theorem XXHZero.Write.correct : XXHZero.Write.spec := by
  intro xxh input
  rcases xxh with _ | x
  · vcgen [XXHZero.Write, reset]; all_goals exact absurd rfl ⟪held none ∧ _⟫.1.choose_spec.1
  vcgen [XXHZero.Write, reset]
  used
  all_goals (try exact Option.some_ne_none _)
  all_goals (try with_reducible assumption)
  all_goals (repeat cases ⟪some _ = some _⟫)
  case vc2.refl => have N := nums ⟪held (some x)⟫.choose_spec; exact ⟨Option.some_ne_none _, N.1, N.2.1⟩
  all_goals (first | have G := goes_reset ⟪_⟫ ⟪fresh _⟫ ⟪_⟫ | have G := goes_same ⟪¬ XXHZero.totalLen _ = 0⟫)
  all_goals (try with_reducible exact add_few ⟪held _⟫ G ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible exact add_nil ⟪held _⟫ G ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible exact add_buf ⟪held _⟫ G ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals have ⟨N1, N2, N3, N4⟩ := goes_nums ⟪held _⟫ G
  all_goals (try exact ⟨Option.some_ne_none _, N1, fun _ e => by cases e; try omega⟩)
  all_goals (try simp only [len64, cut16] at *)
  all_goals omega
go_spec XXHZero.Write.correct
end internal.xxh32
