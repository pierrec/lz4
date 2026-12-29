import Lz4.Go.Parser
import Lz4.Go.Hash
/-! # `parser.descriptor` accepts what `Fmt.Desc` says, and nothing else -/
open Go2Lean Std.WP
open Fmt (le Desc)
open Bridge (bytes bytes_len)
open internal.lz4block (add64 sub64 lt64 le64 zero64 len64 cast_nat)
open Lz4.Block (Byte)
namespace internal.lz4stream
set_option maxHeartbeats 1600000
set_option experimental.vcgen true

/-! ### Flags -/
/-- The flags that a frame can have. -/
structure Fits (f : Nat) : Prop where
  version : f / 64 % 4 = 1
  low : f / 2 % 2 = 0
  mid : f / 256 % 16 = 0
  high : f / 32768 = 0
  code : 4 ≤ f / 4096 % 8
def descOf (f size id : Nat) : Desc where
  linked := f / 32 % 2 == 0
  blockSums := f / 16 % 2 == 1
  contentSum := f / 4 % 2 == 1
  size := if f / 8 % 2 = 1 then some size else none
  dictID := if f % 2 = 1 then some id else none
  maxCode := f / 4096 % 8
theorem fits_le {f size id : Nat} (h : Fits f) : [Fmt.b (descOf f size id).flg, Fmt.b (16 * (descOf f size id).maxCode)] = le 2 f := by
  obtain ⟨a, b, c, d, e⟩ := h
  have e1 : (descOf f size id).flg = f % 256 := by
    have two (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have b0 : (if f % 2 = 1 then some id else none).isSome.toNat = f % 2 := by rcases two f with h | h <;> simp [h]
    have b2 : (f / 4 % 2 == 1).toNat = f / 4 % 2 := by rcases two (f / 4) with h | h <;> simp [h]
    have b3 : (if f / 8 % 2 = 1 then some size else none).isSome.toNat = f / 8 % 2 := by rcases two (f / 8) with h | h <;> simp [h]
    have b4 : (f / 16 % 2 == 1).toNat = f / 16 % 2 := by rcases two (f / 16) with h | h <;> simp [h]
    have b5 : (!(f / 32 % 2 == 0)).toNat = f / 32 % 2 := by rcases two (f / 32) with h | h <;> simp [h]
    simp only [descOf, Desc.flg, b0, b2, b3, b4, b5]; omega
  have e2 : 16 * (descOf f size id).maxCode = f / 256 := by simp only [descOf]; omega
  rw [e1, e2]; simp only [le, List.cons.injEq, and_true]
  apply BitVec.eq_of_toNat_eq; simp [Fmt.b]
theorem fits_of {d : Desc} (o : d.Ok) {f : Nat} (l : f < 65536) (h : [Fmt.b d.flg, Fmt.b (16 * d.maxCode)] = le 2 f) : Fits f := by
  obtain ⟨_, _, a, b⟩ := o
  simp only [le, List.cons.injEq, and_true] at h
  have h1 := Fmt.b_inj h.1; have h2 := Fmt.b_inj h.2
  have u : ∀ x : Bool, x.toNat ≤ 1 := by decide
  simp only [Desc.flg] at h1
  have := u (!d.linked); have := u d.blockSums; have := u d.contentSum; have := u d.size.isSome; have := u d.dictID.isSome
  constructor <;> omega

/-! ### Bytes -/
theorem leValue_cons (a : UInt8) (l : List UInt8) : Binary.leValue (a :: l) = a.toNat + 256 * Binary.leValue l := by
  simp only [Binary.leValue, Binary.beValue, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]; omega
theorem le_value : ∀ l : List UInt8, le l.length (Binary.leValue l) = l.map (·.toBitVec)
  | [] => rfl
  | a :: l => by
    have := UInt8.toNat_lt a
    rw [List.length_cons, le, leValue_cons, show (a.toNat + 256 * Binary.leValue l) / 256 = Binary.leValue l by omega, le_value l, List.map_cons]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [Fmt.b]
theorem le_take {s : Slice UInt8} {k x : Nat} (l : k ≤ s.data.size) (h : x = Binary.valueOf false (s.data.toList.take k)) : le k x = (bytes s).take k := by
  have := le_value (s.data.toList.take k)
  rw [List.length_take, Array.length_toList, Nat.min_eq_left l] at this
  rw [h, bytes, ← List.map_take]; exact this

/-! ### Bits -/
theorem bit (f : UInt16) (k : Nat) (h : k < 16) : ((f >>> UInt16.ofNat k) &&& 1 = 0) ↔ f.toNat / 2 ^ k % 2 = 0 := by
  rw [← UInt16.toNat_inj, UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show _ &&& (2 ^ 1 - 1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod, UInt16.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt h]
theorem and_mod (f : UInt16) (k n : Nat) (h : k < 16) (hn : n < 16) : ((f >>> UInt16.ofNat k) &&& UInt16.ofNat (2 ^ n - 1)).toNat = f.toNat / 2 ^ k % 2 ^ n := by
  have : 2 ^ n < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hn
  rw [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt16.toNat_ofNat', UInt16.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide),
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (a := 2 ^ n - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod]
theorem size_bit (f : UInt16) : (f >>> 3) &&& 1 = 0 ↔ f.toNat / 8 % 2 = 0 := bit f 3 (by decide)
theorem dict_bit (f : UInt16) : f &&& 1 = 0 ↔ f.toNat % 2 = 0 := by simpa using bit f 0 (by decide)
theorem version_bits (f : UInt16) : (f >>> 6) &&& 3 = 1 ↔ f.toNat / 64 % 4 = 1 := by
  rw [← UInt16.toNat_inj]; exact iff_of_eq (congrArg (· = 1) (and_mod f 6 2 (by decide) (by decide)))
theorem code_bits (f : UInt16) : ((conv ((f >>> 12) &&& 7) : UInt8)).toNat = f.toNat / 4096 % 8 := by
  have := and_mod f 12 3 (by decide) (by decide)
  show (UInt8.ofInt (((f >>> 12) &&& 7).toNat : Int)).toNat = _
  rw [show ((f >>> 12) &&& 7).toNat = f.toNat / 4096 % 8 from this]; simp [UInt8.ofInt]; omega
/-- 36610 has bits 1, 8 to 11, and 15. -/
theorem reserved_bits (f : UInt16) : f &&& 36610 = 0 ↔ f.toNat / 2 % 2 = 0 ∧ f.toNat / 256 % 16 = 0 ∧ f.toNat / 32768 = 0 := by
  have l := UInt16.toNat_lt f
  have h : f &&& 36610 = 0 ↔ ∀ i, i < 16 → (f.toNat.testBit i && Nat.testBit 36610 i) = false := by
    rw [← UInt16.toNat_inj, UInt16.toNat_and]
    constructor
    · intro h i _; have := congrArg (·.testBit i) h; simpa using this
    · intro h; apply Nat.eq_of_testBit_eq; intro i
      by_cases c : i < 16
      · have := h i c; simpa using this
      · have : f.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
  have t (i : Nat) : f.toNat.testBit i = decide (f.toNat / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [h]
  constructor
  · intro h
    have b1 := h 1 (by decide); have b8 := h 8 (by decide); have b9 := h 9 (by decide); have b10 := h 10 (by decide); have b11 := h 11 (by decide); have b15 := h 15 (by decide)
    simp only [t, show Nat.testBit 36610 1 = true by decide, show Nat.testBit 36610 8 = true by decide, show Nat.testBit 36610 9 = true by decide, show Nat.testBit 36610 10 = true by decide,
      show Nat.testBit 36610 11 = true by decide, show Nat.testBit 36610 15 = true by decide, Bool.and_true, decide_eq_false_iff_not, Nat.reducePow] at b1 b8 b9 b10 b11 b15
    omega
  · rintro ⟨h1, h2, h3⟩ i hi
    by_cases c : i = 1 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 15
    · rw [t]; rcases c with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> simp <;> omega
    · have : Nat.testBit 36610 i = false := by revert c; revert i; decide
      simp [this]
theorem len_eq {f : UInt16} {n : Int64} (h : DescriptorFlags.descriptorLen' f = .ok n) : n.toInt = 3 + 8 * (f.toNat / 8 % 2 : Nat) + 4 * (f.toNat % 2 : Nat) := by
  unfold DescriptorFlags.descriptorLen' DescriptorFlags.Size DescriptorFlags.DictID at h
  have a := size_bit f; have b := dict_bit f
  by_cases h1 : (f >>> 3) &&& 1 = 0 <;> by_cases h2 : f &&& 1 = 0 <;> simp only [h1, h2, true_iff, false_iff] at a b <;>
    simp [h1, h2, bind, Except.bind, pure, Except.pure] at h <;> subst h <;> simp <;> omega

/-! ### Slices -/
theorem bytes_part {a s : Slice UInt8} {o m : Nat} (z : a.data.size = m) (l : o + m ≤ s.data.size) (h : ∀ k : Nat, k < a.data.size → a.data[k]! = s.data[o + k]!) :
    bytes a = ((bytes s).drop o).take m := by
  refine xxh32.bytes_eq (by simp [bytes_len]; omega) fun k hk => ?_
  have hk : k < m := by simp [bytes_len] at hk; omega
  rw [h k (by omega), ← xxh32.bytes_getD]
  simp [List.getD_eq_getElem?_getD, hk]
/-- A descriptor, with its checksum. -/
def Sealed (d : Desc) (l : List Byte) : Prop := d.Ok ∧ l = d.fields ++ [Fmt.b (Fmt.xxh32 d.fields / 256)]
theorem sealed_of {l : List Byte} {f size id : Nat} (F : Fits f) (h2 : l.take 2 = le 2 f) (hl : l.length = 3 + 8 * (f / 8 % 2) + 4 * (f % 2)) (l1 : size < 2 ^ 64) (l2 : id < 2 ^ 32)
    (h8 : f / 8 % 2 = 1 → (l.drop 2).take 8 = le 8 size) (h4 : f % 2 = 1 → (l.drop (l.length - 5)).take 4 = le 4 id)
    (hc : l.getD (l.length - 1) 0 = Fmt.b (Fmt.xxh32 (l.take (l.length - 1)) / 256)) : Sealed (descOf f size id) l := by
  have e : (descOf f size id).fields = l.take (l.length - 1) := by
    show Fmt.b _ :: Fmt.b _ :: (_ ++ _) = _
    rw [show ∀ (a b : Byte) t, a :: b :: t = [a, b] ++ t from fun _ _ _ => rfl, fits_le F, ← h2]
    simp only [descOf]
    rcases (by omega : f / 8 % 2 = 0 ∨ f / 8 % 2 = 1) with h | h <;> rcases (by omega : f % 2 = 0 ∨ f % 2 = 1) with h' | h' <;>
      simp only [h, h', ite_true, ite_false, Option.elim, Nat.zero_ne_one, List.append_nil, List.nil_append] at hl h8 h4 ⊢
    · rw [hl]
    · rw [← h4 trivial, hl]; exact (List.take_add (i := 2) (j := 4)).symm
    · rw [← h8 trivial, hl]; exact (List.take_add (i := 2) (j := 8)).symm
    · rw [← h8 trivial, ← h4 trivial, hl]; show _ = l.take (2 + 8 + 4)
      rw [List.take_add, List.take_add, List.append_assoc]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n; simp only [descOf]; split <;> simp; omega
  · intro n; simp only [descOf]; split <;> simp; omega
  · exact F.code
  · simp only [descOf]; omega
  · rw [e, ← hc]
    have p : l.length - 1 < l.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p, Option.getD_some, List.take_append_getElem p, Nat.sub_add_cancel (by omega), List.take_length]
theorem Sealed.fits {d : Desc} {l : List Byte} {f : Nat} (s : Sealed d l) (lt : f < 65536) (h2 : l.take 2 = le 2 f) : Fits f := by
  refine fits_of s.1 lt ?_
  rw [← h2, s.2]; rfl
theorem Sealed.sum {d : Desc} {l : List Byte} (s : Sealed d l) : l.getD (l.length - 1) 0 = Fmt.b (Fmt.xxh32 (l.take (l.length - 1)) / 256) := by
  rw [s.2]; simp [List.getD_eq_getElem?_getD]
/-- What the parser is after it. -/
structure Took (l : List Byte) (q : parser) : Prop where
  next : q.next = 3
  legacy : q.legacy = false
  size : q.size = 0
  sealed : Sealed (descOf q.Descriptor.Flags.toNat q.Descriptor.ContentSize.toNat q.Descriptor.DictID.toNat) l
  most : q.most.toInt = (descOf q.Descriptor.Flags.toNat 0 0).max
theorem flags_eq {b : Slice UInt8} {f g : UInt16} (z : 2 ≤ b.data.size) (hf : (bytes b).take 2 = le 2 f.toNat) (h : g.toNat = Binary.valueOf false (b.data.toList.take 2)) : f = g := by
  have := (le_take z h).trans hf
  have := Fmt.le_inj (k := 2) (r := []) (s := []) (UInt16.toNat_lt g) (UInt16.toNat_lt f) (by simpa using this)
  exact UInt16.toNat_inj.1 this.1.symm
theorem last_eq {b : Slice UInt8} (z : 1 ≤ b.data.size) : (b.len - 1).toInt = b.data.size - 1 := by
  have := b.size_lt; have o : (1 : Int64).toInt = 1 := rfl
  rw [sub64, len64, o] <;> rw [len64, o] <;> omega
theorem sum_eq {a b : Slice UInt8} {r : UInt32} (z : 1 ≤ b.data.size) (ha : (a.data.size : Int) = (b.len - 1).toInt - 0 ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[Int.toNat 0 + k]!)
    (hr : xxh32.checks a r) : (conv (r >>> 8) : UInt8).toBitVec = Fmt.b (Fmt.xxh32 ((bytes b).take ((bytes b).length - 1)) / 256) := by
  have e := last_eq z
  have := bytes_part (a := a) (s := b) (o := 0) (m := b.data.size - 1) (by omega) (by omega) (by simpa using ha.2)
  rw [xxh32.conv_8, hr, this, List.drop_zero, bytes_len]
theorem last_byte {b : Slice UInt8} (z : 1 ≤ b.data.size) : (bytes b).getD ((bytes b).length - 1) 0 = (b.data[(b.len - 1).toInt.toNat]!).toBitVec := by
  rw [xxh32.bytes_getD, bytes_len, last_eq z, show ((b.data.size : Int) - 1).toNat = b.data.size - 1 by omega]
theorem sum_iff {a b : Slice UInt8} {r : UInt32} (z : 1 ≤ b.data.size) (ha : (a.data.size : Int) = (b.len - 1).toInt - 0 ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[Int.toNat 0 + k]!)
    (hr : xxh32.checks a r) : b.data[(b.len - 1).toInt.toNat]! = conv (r >>> 8) ↔ (bytes b).getD ((bytes b).length - 1) 0 = Fmt.b (Fmt.xxh32 ((bytes b).take ((bytes b).length - 1)) / 256) := by
  rw [last_byte z, ← sum_eq z ha hr, UInt8.toBitVec_inj]
theorem field {a b : Slice UInt8} {o k x : Nat} {i : Int} (ha : (a.data.size : Int) = b.data.size - i ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[i.toNat + k]!)
    (e : i = o) (l : o + k ≤ b.data.size) (hx : x = Binary.valueOf false (a.data.toList.take k)) : ((bytes b).drop o).take k = le k x := by
  subst e
  have := bytes_part (a := a) (s := b) (o := o) (m := b.data.size - o) (by omega) (by omega) (by simpa using ha.2)
  rw [le_take (by omega) hx, this, List.take_take, Nat.min_eq_left (by omega)]
theorem valid_iff (x : UInt8) : (x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) ↔ 4 ≤ x.toNat ∧ x.toNat ≤ 7 := by
  simp only [← UInt8.toNat_inj, show (4 : UInt8).toNat = 4 from rfl, show (5 : UInt8).toNat = 5 from rfl, show (6 : UInt8).toNat = 6 from rfl, show (7 : UInt8).toNat = 7 from rfl]; omega
theorem not_three {x : UInt8} (h : x = 3) (v : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) : False := by subst h; revert v; decide
theorem most_eq {x : UInt8} {f : Nat} (v : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) (h : x.toNat = f / 4096 % 8) :
    (if ((8 : UInt8) + ((2 : UInt8) * x)).toNat < 64 then ((1 : Int64) <<< Int64.ofNat ((8 : UInt8) + ((2 : UInt8) * x)).toNat) else 0).toInt = (descOf f 0 0).max := by
  simp only [Desc.max, descOf, ← h]
  rcases v with rfl | rfl | rfl | rfl <;> rfl
theorem descriptor_spec {p : parser} {b : Slice UInt8} {f : UInt16} {n : Int64} (hf : (bytes b).take 2 = le 2 f.toNat) (hn : DescriptorFlags.descriptorLen' f = .ok n)
    (hb : (b.data.size : Int) = n.toInt) :
    ⦃ fun _ => True ⦄ parser.descriptor (some p) b ⦃ fun r _ => ∃ q, r.2 = some q ∧ (r.1 = none → Took (bytes b) q) ∧ (r.1 ≠ none → ∀ d, ¬ Sealed d (bytes b)) ⦄ := by
  have z := len_eq hn
  have z2 : 2 ≤ b.data.size := by omega
  have z1 : 1 ≤ b.data.size := by omega
  have last := last_eq z1
  have five (h : 5 ≤ b.data.size) : (b.len - 1 - 4).toInt = b.data.size - 5 := by
    have := b.size_lt; have o : (4 : Int64).toInt = 4 := rfl
    rw [sub64, last, o]
    · omega
    all_goals (rw [last, o]; omega)
  have t0 : (0 : Int64).toInt = 0 := rfl
  have t2 : (2 : Int64).toInt = 2 := rfl
  have t4 : (4 : Int64).toInt = 4 := rfl
  have h31 := b.size_lt
  have L : (bytes b).length = b.data.size := bytes_len b
  have LT := UInt16.toNat_lt f
  unfold parser.descriptor descriptorChecksum
  simp only [Ptr.get, Ptr.modify, DescriptorFlags.Size, DescriptorFlags.DictID, DescriptorFlags.Version, DescriptorFlags.BlockSizeIndex, pure_bind, liftM_pure, decide_eq_true_eq]
  vcgen [internal.lz4block.BlockSizeIndex.IsValid, internal.lz4block.BlockSizeIndex.Size]
  all_goals (try simp only [cast_nat, len64, zero64] at *)
  all_goals (try (have e := flags_eq z2 hf ⟪_ = Binary.valueOf false (List.take 2 b.data.toList)⟫; subst e))
  all_goals (try simp only [size_bit] at *)
  all_goals (try simp only [dict_bit, version_bits, reserved_bits, Classical.not_not] at *)
  all_goals (try omega)
  all_goals (try (have F := five (by omega)))
  all_goals (try (have S := sum_iff z1 ⟪_ = (b.len - 1).toInt - 0 ∧ _⟫ ⟪xxh32.checks _ _⟫))
  all_goals (try omega)
  -- What it does not accept.
  all_goals try (
    refine ⟨_, rfl, fun h => absurd h (by simp only [errorfW, toErr, reduceCtorEq, not_false_eq_true]), fun _ d s => ?_⟩
    have ⟨f1, f2, f3, f4, f5⟩ := s.fits LT hf
    first
      | exact absurd (S.2 s.sum) ⟪¬ b.data[(b.len - 1).toInt.toNat]! = _⟫
      | (exfalso; omega)
      | exact absurd ((valid_iff (conv ((f >>> 12) &&& 7))).2 (by rw [code_bits]; omega)) (by assumption))
  -- No index is 3 and one of these.
  all_goals try exact (not_three (x := conv ((f >>> 12) &&& 7)) (by assumption) (by assumption)).elim
  -- What it accepts.
  all_goals (
    have v : (_ ∨ _) := (by assumption : conv ((f >>> 12) &&& 7) = (4 : UInt8) ∨ conv ((f >>> 12) &&& 7) = (5 : UInt8) ∨ conv ((f >>> 12) &&& 7) = (6 : UInt8) ∨ conv ((f >>> 12) &&& 7) = (7 : UInt8))
    have fit : Fits f.toNat := ⟨by omega, by omega, by omega, by omega, code_bits f ▸ ((valid_iff _).1 v).1⟩
    have len : (bytes b).length = 3 + 8 * (f.toNat / 8 % 2) + 4 * (f.toNat % 2) := by omega
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, sealed_of fit hf len (UInt64.toNat_lt _) (UInt32.toNat_lt _) (fun h => ?h8) (fun h => ?h4) (S.1 (by assumption)), most_eq v (code_bits f)⟩⟩
    case h8 => dsimp only at h ⊢; first | (exfalso; omega) | exact field ⟪_ = _ - Int64.toInt 2 ∧ _⟫ rfl (by omega) ⟪_ = Binary.valueOf false (List.take 8 _)⟫
    case h4 => dsimp only at h ⊢; first | (exfalso; omega) | exact field ⟪_ = _ - (b.len - 1 - 4).toInt ∧ _⟫ (by omega) (by omega) ⟪_ = Binary.valueOf false (List.take 4 _)⟫)
end internal.lz4stream
