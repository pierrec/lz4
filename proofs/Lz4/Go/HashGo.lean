import Lz4.Go.Contracts
import Lz4.Go.Hash
/-! # The checksum in Go

`checksumZeroGo` and `updateGo` are what `ChecksumZero` and `update` call on a system, or with a build tag, for which there is no assembly. They
keep the same contracts, so what `Hash.lean` proves of `Write` holds there too. -/
open Go2Lean Std.WP
open Fmt.XXH32
open Bridge (bytes bytes_len)
open internal.lz4block (add64 sub64 lt64 le64 zero64 len64 cast_nat)
open Lz4.Block (Byte)
namespace internal.xxh32
set_option maxHeartbeats 16000000
set_option experimental.vcgen true
@[spec] theorem rol13_spec (u : UInt32) : ⦃ True ⦄ rol13 u ⦃ fun r => r.toBitVec = u.toBitVec.rotateLeft 13 ⦄ := by rol rol13

/-! ### Stripes -/
/-- `a := s[n:n+m]`. -/
theorem bytes_part {a s : Slice UInt8} {n m : Nat} (z : a.data.size = m) (l : n + m ≤ s.data.size) (h : ∀ k : Nat, k < a.data.size → a.data[k]! = s.data[n + k]!) :
    bytes a = ((bytes s).drop n).take m := by
  refine bytes_eq (by rw [List.length_take, List.length_drop, bytes_len]; omega) fun k hk => ?_
  rw [List.length_take, List.length_drop, bytes_len] at hk
  rw [h k (by omega), ← bytes_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
theorem stripe_one {s : List Byte} (h : s.length = 16) (v : Lanes) : (stripes 1 v s).1 =
    ⟨round v.v1 (word (s.take 4)), round v.v2 (word ((s.drop 4).take 4)), round v.v3 (word ((s.drop 8).take 4)), round v.v4 (word ((s.drop 12).take 4))⟩ := by
  match s, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
/-- `s` is whole stripes, and `t` is one more. -/
theorem stripes_more {s t : List Byte} (h : s.length % 16 = 0) (ht : t.length = 16) (v : Lanes) :
    (stripes (s ++ t).length v (s ++ t)).1 = (stripes 1 (stripes s.length v s).1 t).1 := by
  rw [Lz4.XXH32.stripes_append s.length (g := 1) v s t (by omega) (by omega) (by rw [List.length_append]; omega), Lz4.XXH32.stripes_rest _ _ _ (by omega), h, Nat.sub_zero,
    List.drop_length, List.nil_append]
/-- `s` is whole stripes, and `t` is less than one. -/
theorem stripes_end {s t : List Byte} (h : s.length % 16 = 0) (ht : t.length < 16) (v : Lanes) :
    stripes (s ++ t).length v (s ++ t) = ((stripes s.length v s).1, t) := by
  rw [Lz4.XXH32.stripes_append s.length (g := 0) v s t (by omega) (by omega) (by rw [List.length_append]; omega), Lz4.XXH32.stripes_rest _ _ _ (by omega), h, Nat.sub_zero,
    List.drop_length, List.nil_append]; rfl

section
variable {s t t0 t1 t2 t3 : Slice UInt8} {v1 v2 v3 v4 w r w0 w1 w2 w3 r0 r1 r2 r3 : UInt32}
theorem round_at {k : Int64} {n : Nat} (hk : k.toInt = n) (z : (t.data.size : Int) = s.data.size - k.toInt)
    (e : ∀ j : Nat, j < t.data.size → t.data[j]! = s.data[k.toInt.toNat + j]!) (hw : w.toNat = Binary.valueOf false (t.data.toList.take 4))
    (hr : r.toBitVec = (v1 + w * 2246822519).toBitVec.rotateLeft 13) : (r * 2654435761).toBitVec = round v1.toBitVec (word (((bytes s).drop n).take 4)) := by
  rw [hk, Int.toNat_natCast] at e
  rw [← bytes_cut (by omega) e, UInt32.toBitVec_mul, hr, UInt32.toBitVec_add, UInt32.toBitVec_mul, word_of_le hw]; rfl
/-- What a loop does with the stripe `s`. -/
theorem stripe_go (l : (s.data.size : Int) = Int64.toInt 16 - Int64.toInt 0)
    (z0 : (t0.data.size : Int) = s.data.size - Int64.toInt 0) (e0 : ∀ j : Nat, j < t0.data.size → t0.data[j]! = s.data[(Int64.toInt 0).toNat + j]!)
    (h0 : w0.toNat = Binary.valueOf false (t0.data.toList.take 4)) (q0 : r0.toBitVec = (v1 + w0 * 2246822519).toBitVec.rotateLeft 13)
    (z1 : (t1.data.size : Int) = s.data.size - Int64.toInt 4) (e1 : ∀ j : Nat, j < t1.data.size → t1.data[j]! = s.data[(Int64.toInt 4).toNat + j]!)
    (h1 : w1.toNat = Binary.valueOf false (t1.data.toList.take 4)) (q1 : r1.toBitVec = (v2 + w1 * 2246822519).toBitVec.rotateLeft 13)
    (z2 : (t2.data.size : Int) = s.data.size - Int64.toInt 8) (e2 : ∀ j : Nat, j < t2.data.size → t2.data[j]! = s.data[(Int64.toInt 8).toNat + j]!)
    (h2 : w2.toNat = Binary.valueOf false (t2.data.toList.take 4)) (q2 : r2.toBitVec = (v3 + w2 * 2246822519).toBitVec.rotateLeft 13)
    (z3 : (t3.data.size : Int) = s.data.size - Int64.toInt 12) (e3 : ∀ j : Nat, j < t3.data.size → t3.data[j]! = s.data[(Int64.toInt 12).toNat + j]!)
    (h3 : w3.toNat = Binary.valueOf false (t3.data.toList.take 4)) (q3 : r3.toBitVec = (v4 + w3 * 2246822519).toBitVec.rotateLeft 13) :
    (⟨(r0 * 2654435761).toBitVec, (r1 * 2654435761).toBitVec, (r2 * 2654435761).toBitVec, (r3 * 2654435761).toBitVec⟩ : Lanes) =
      (stripes 1 ⟨v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec⟩ (bytes s)).1 := by
  have l : s.data.size = 16 := by have : (s.data.size : Int) = 16 := l; omega
  rw [stripe_one (by rw [bytes_len]; exact l), round_at (n := 0) rfl z0 e0 h0 q0, round_at (n := 4) rfl z1 e1 h1 q1,
    round_at (n := 8) rfl z2 e2 h2 q2, round_at (n := 12) rfl z3 e3 h3 q3]; rfl
end

/-! ### `updateGo` -/
section
variable {v : Slice UInt32} {buf : Option (Slice UInt8)} {input i i' s : Slice UInt8} {v1 v2 v3 v4 r1 r2 r3 r4 : UInt32}
theorem lanesOf_at (v : Slice UInt32) : lanesOf (v.data.toList.map (·.toBitVec)) = ⟨v.data[0]!.toBitVec, v.data[1]!.toBitVec, v.data[2]!.toBitVec, v.data[3]!.toBitVec⟩ := by
  simp only [at_get]; rfl
theorem whole (A : arrays (some v) buf) : (buf.elim [] bytes).length % 16 = 0 := by
  rcases buf with _ | b
  · rfl
  · show (bytes b).length % 16 = 0
    rw [bytes_len, A.2.2 b rfl]
theorem rounds_nil : rounds (some v) none input input v.data[(Int64.toInt 0).toNat]! v.data[(Int64.toInt 1).toNat]! v.data[(Int64.toInt 2).toNat]! v.data[(Int64.toInt 3).toNat]! :=
  ⟨0, by omega, rfl, by rw [Option.getD_some, lanesOf_at]; rfl⟩
theorem rounds_buf {b t1 t2 t3 : Slice UInt8} {w0 w1 w2 w3 r0 r1 r2 r3 : UInt32} (l : b.data.size = 16)
    (h0 : w0.toNat = Binary.valueOf false (b.data.toList.take 4)) (q0 : r0.toBitVec = (v.data[(Int64.toInt 0).toNat]! + w0 * 2246822519).toBitVec.rotateLeft 13)
    (z1 : (t1.data.size : Int) = b.data.size - Int64.toInt 4) (e1 : ∀ j : Nat, j < t1.data.size → t1.data[j]! = b.data[(Int64.toInt 4).toNat + j]!)
    (h1 : w1.toNat = Binary.valueOf false (t1.data.toList.take 4)) (q1 : r1.toBitVec = (v.data[(Int64.toInt 1).toNat]! + w1 * 2246822519).toBitVec.rotateLeft 13)
    (z2 : (t2.data.size : Int) = b.data.size - Int64.toInt 8) (e2 : ∀ j : Nat, j < t2.data.size → t2.data[j]! = b.data[(Int64.toInt 8).toNat + j]!)
    (h2 : w2.toNat = Binary.valueOf false (t2.data.toList.take 4)) (q2 : r2.toBitVec = (v.data[(Int64.toInt 2).toNat]! + w2 * 2246822519).toBitVec.rotateLeft 13)
    (z3 : (t3.data.size : Int) = b.data.size - Int64.toInt 12) (e3 : ∀ j : Nat, j < t3.data.size → t3.data[j]! = b.data[(Int64.toInt 12).toNat + j]!)
    (h3 : w3.toNat = Binary.valueOf false (t3.data.toList.take 4)) (q3 : r3.toBitVec = (v.data[(Int64.toInt 3).toNat]! + w3 * 2246822519).toBitVec.rotateLeft 13) :
    rounds (some v) (some b) input input (r0 * 2654435761) (r1 * 2654435761) (r2 * 2654435761) (r3 * 2654435761) := by
  have z : (b.data.size : Int) = 16 := by omega
  refine ⟨0, by omega, rfl, ?_⟩
  rw [stripe_go z (show _ = _ - (0 : Int) by omega) (fun j _ => by rw [show (Int64.toInt 0).toNat + j = j from Nat.zero_add j]) h0 q0 z1 e1 h1 q1 z2 e2 h2 q2 z3 e3 h3 q3, Option.getD_some, lanesOf_at]
  have := stripes_more (s := []) (t := bytes b) rfl (by rw [bytes_len, l]) ⟨v.data[0]!.toBitVec, v.data[1]!.toBitVec, v.data[2]!.toBitVec, v.data[3]!.toBitVec⟩
  rw [List.nil_append] at this
  rw [Nat.mul_zero, List.take_zero, List.append_nil]
  exact this.symm
theorem rounds_step (A : arrays (some v) buf) (R : rounds (some v) buf input i v1 v2 v3 v4) (l : Int64.toInt 16 ≤ i.data.size)
    (z : (s.data.size : Int) = Int64.toInt 16 - Int64.toInt 0) (e : ∀ k : Nat, k < s.data.size → s.data[k]! = i.data[(Int64.toInt 0).toNat + k]!)
    (z' : (i'.data.size : Int) = i.data.size - Int64.toInt 16) (e' : ∀ k : Nat, k < i'.data.size → i'.data[k]! = i.data[(Int64.toInt 16).toNat + k]!)
    (G : (⟨r1.toBitVec, r2.toBitVec, r3.toBitVec, r4.toBitVec⟩ : Lanes) = (stripes 1 ⟨v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec⟩ (bytes s)).1) :
    rounds (some v) buf input i' r1 r2 r3 r4 := by
  obtain ⟨n, h1, h2, h3⟩ := R
  have l : (16 : Int) ≤ i.data.size := l
  have z : (s.data.size : Int) = 16 := z
  have z' : (i'.data.size : Int) = i.data.size - 16 := z'
  have S := bytes_part (m := 16) (n := 0) (by omega) (by omega) e
  have I := bytes_cut (n := 16) (by omega) e'
  have W := whole A
  refine ⟨n + 1, by omega, by rw [I, h2, List.drop_drop, Nat.mul_succ], ?_⟩
  have T : (bytes input).take (16 * (n + 1)) = (bytes input).take (16 * n) ++ bytes s := by
    rw [S, h2, List.drop_zero, show 16 * (n + 1) = 16 * n + 16 by omega, List.take_add]
  rw [T, ← List.append_assoc, stripes_more _ (by rw [bytes_len]; omega), ← h3, G]
  rw [List.length_append, List.length_take, bytes_len]; omega
theorem rounds_end {a b c d : Slice UInt32} (A : arrays (some v) buf) (R : rounds (some v) buf input i v1 v2 v3 v4) (l : ¬ Int64.toInt 16 ≤ i.data.size)
    (za : a.data.size = v.data.size) (ha : ∀ k : Nat, a.data[k]! = if k = (Int64.toInt 0).toNat then v1 else v.data[k]!)
    (zb : b.data.size = a.data.size) (hb : ∀ k : Nat, b.data[k]! = if k = (Int64.toInt 1).toNat then v2 else a.data[k]!)
    (zc : c.data.size = b.data.size) (hc : ∀ k : Nat, c.data[k]! = if k = (Int64.toInt 2).toNat then v3 else b.data[k]!)
    (zd : d.data.size = c.data.size) (hd : ∀ k : Nat, d.data[k]! = if k = (Int64.toInt 3).toNat then v4 else c.data[k]!) : updated (some v) buf input (some d) := by
  obtain ⟨n, h1, h2, h3⟩ := R
  have l : ¬ (16 : Int) ≤ i.data.size := l
  have W := whole A
  have A1 : v.data.size = 4 := A.2.1
  refine ⟨Option.some_ne_none _, by rw [Option.getD_some]; omega, ?_⟩
  have T : bytes input = (bytes input).take (16 * n) ++ bytes i := by rw [h2, List.take_append_drop]
  have L : lanesOf (d.data.toList.map (·.toBitVec)) = ⟨v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec⟩ := by
    rw [lanesOf_at, hd 0, hd 1, hd 2, hd 3, hc 0, hc 1, hc 2, hb 0, hb 1, ha 0]; rfl
  rw [Option.getD_some, L, h3]
  conv => rhs; rw [T, ← List.append_assoc]
  rw [stripes_end (t := bytes i) _ (by rw [bytes_len]; omega)]
  rw [List.length_append, List.length_take, bytes_len]; omega
end
macro "consts" : tactic => `(tactic| (
  have c0 : (0 : Int64).toInt = 0 := rfl
  have c1 : (1 : Int64).toInt = 1 := rfl
  have c2 : (2 : Int64).toInt = 2 := rfl
  have c3 : (3 : Int64).toInt = 3 := rfl
  have c4 : (4 : Int64).toInt = 4 := rfl
  have c8 : (8 : Int64).toInt = 8 := rfl
  have c12 : (12 : Int64).toInt = 12 := rfl
  have c16 : (16 : Int64).toInt = 16 := rfl))
theorem updateGo.correct : updateGo.spec := by
  intro v buf input
  rcases v with _ | v
  · vcgen [updateGo]; all_goals exact absurd rfl ⟪arrays none _ ∧ _⟫.1.1
  rcases buf with _ | b
  · vcgen [updateGo]
    used
    all_goals (try exact Option.some_ne_none _)
    all_goals have A := ⟪arrays _ _⟫.2.1
    all_goals (try simp only [Option.getD_some, le64, len64] at *)
    all_goals (try (consts; omega))
    · exact absurd ⟪Option.isSome none = true⟫ (by decide)
    · exact rounds_nil
    · exact rounds_end ⟪arrays _ _⟫ ⟪rounds _ _ _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫
    · exact rounds_step ⟪arrays _ _⟫ ⟪rounds _ _ _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (stripe_go ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  · vcgen [updateGo]
    used
    all_goals (try exact Option.some_ne_none _)
    all_goals have A := ⟪arrays _ _⟫.2.1
    all_goals have B := ⟪arrays _ _⟫.2.2 b rfl
    all_goals (try simp only [Option.getD_some, le64, len64] at *)
    all_goals (try (consts; omega))
    all_goals (try exact absurd rfl ⟪¬ Option.isSome (some b) = true⟫)
    · exact rounds_buf B ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫
    · exact rounds_end ⟪arrays _ _⟫ ⟪rounds _ _ _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫
    · exact rounds_step ⟪arrays _ _⟫ ⟪rounds _ _ _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (stripe_go ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)

/-! ### `checksumZeroGo` -/
theorem conv_i64 (s : Slice UInt8) : (conv s.len : UInt32).toBitVec = BitVec.ofNat 32 s.data.size := by
  show (UInt32.ofInt s.len.toInt).toBitVec = _
  rw [len64]; apply BitVec.eq_of_toNat_eq; simp [UInt32.ofInt]; omega
section
variable {input i a s : Slice UInt8} {p p' : Int64} {v1 v2 v3 v4 r1 r2 r3 r4 h r w x y : UInt32}
theorem striped_nil : striped input 0 606290984 2246822519 0 1640531535 := zero_lanes.symm
theorem striped_step (S : striped input p v1 v2 v3 v4) (p0 : 0 ≤ p.toInt) (m : p.toInt.tmod 16 = 0) (q : p'.toInt = p.toInt + 16) (l : p.toInt + 16 ≤ input.data.size)
    (zi : (i.data.size : Int) = input.data.size - p.toInt) (ei : ∀ k : Nat, k < i.data.size → i.data[k]! = input.data[p.toInt.toNat + k]!)
    (z : (s.data.size : Int) = Int64.toInt 16 - Int64.toInt 0) (e : ∀ k : Nat, k < s.data.size → s.data[k]! = i.data[(Int64.toInt 0).toNat + k]!)
    (G : (⟨r1.toBitVec, r2.toBitVec, r3.toBitVec, r4.toBitVec⟩ : Lanes) = (stripes 1 ⟨v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec⟩ (bytes s)).1) :
    striped input p' r1 r2 r3 r4 := by
  rw [Int.tmod_eq_emod_of_nonneg p0] at m
  have z : (s.data.size : Int) = 16 := z
  have E := bytes_part (m := 16) (n := 0) (by omega) (by omega) e
  rw [bytes_cut (by omega) ei, List.drop_zero] at E
  have L : ((bytes input).take p.toInt.toNat).length = p.toInt.toNat := by rw [List.length_take, bytes_len]; omega
  have := stripes_more (s := (bytes input).take p.toInt.toNat) (t := bytes s) (by omega) (by rw [bytes_len]; omega) start
  rw [E, ← List.take_add, L, ← E, ← S, ← G, List.length_take, bytes_len, show min (p.toInt.toNat + 16) input.data.size = p.toInt.toNat + 16 by omega] at this
  unfold striped; rw [q, show (p.toInt + 16).toNat = p.toInt.toNat + 16 by omega]; exact this.symm
theorem finishes_short (l : (input.data.size : Int) < Int64.toInt 16) : finishes input input 0 (conv input.len + 374761393) := by
  have l : (input.data.size : Int) < 16 := l
  unfold finishes Fmt.xxh32
  rw [show (0 : Int64).toInt.toNat = 0 from rfl, List.drop_zero, bytes_len, ite_eq_left (by omega), UInt32.toBitVec_add, conv_i64, BitVec.add_comm]; rfl
theorem finishes_long {a b c d : UInt32} (S : striped input p v1 v2 v3 v4) (p0 : 0 ≤ p.toInt) (m : p.toInt.tmod 16 = 0) (l : p.toInt ≤ input.data.size)
    (l' : (input.data.size : Int) < p.toInt + 16) (g : ¬ (input.data.size : Int) < Int64.toInt 16)
    (z : (i.data.size : Int) = input.data.size - p.toInt) (e : ∀ k : Nat, k < i.data.size → i.data[k]! = input.data[p.toInt.toNat + k]!)
    (ha : a.toBitVec = v1.toBitVec.rotateLeft 1) (hb : b.toBitVec = v2.toBitVec.rotateLeft 7) (hc : c.toBitVec = v3.toBitVec.rotateLeft 12)
    (hd : d.toBitVec = v4.toBitVec.rotateLeft 18) : finishes input i 0 (conv input.len + (a + b + c + d)) := by
  have g : ¬ (input.data.size : Int) < 16 := g
  rw [Int.tmod_eq_emod_of_nonneg p0] at m
  have I := bytes_cut (n := p.toInt.toNat) (by omega) e
  have L : ((bytes input).take p.toInt.toNat).length = p.toInt.toNat := by rw [List.length_take, bytes_len]; omega
  have T := stripes_end (s := (bytes input).take p.toInt.toNat) (t := bytes i) (by omega) (by rw [bytes_len]; omega) start
  rw [I, List.take_append_drop, L, ← S, ← I] at T
  unfold finishes Fmt.xxh32
  rw [show (0 : Int64).toInt.toNat = 0 from rfl, List.drop_zero, ite_eq_right (by rw [bytes_len]; omega), T, bytes_len]
  simp only [UInt32.toBitVec_add, conv_i64, ha, hb, hc, hd]; rw [BitVec.add_comm]; rfl
theorem finishes_word (m : finishes input i p h) (p0 : 0 ≤ p.toInt) (l : p.toInt + 4 ≤ i.data.size) (q : p'.toInt = p.toInt + 4)
    (z : (a.data.size : Int) = p'.toInt - p.toInt) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = i.data[p.toInt.toNat + k]!)
    (hw : w.toNat = Binary.valueOf false (a.data.toList.take 4)) (hr : r.toBitVec = (h + w * 3266489917).toBitVec.rotateLeft 17) : finishes input i p' (r * 668265263) := by
  have he : (r * 668265263).toBitVec = (h.toBitVec + w.toBitVec * p3).rotateLeft 17 * p4 := by rw [UInt32.toBitVec_mul, hr]; rfl
  unfold finishes at m ⊢
  rw [← m, he, q, show (p.toInt + 4).toNat = p.toInt.toNat + 4 by omega, tail_word (p := p.toInt.toNat) (by rw [bytes_len]; omega), word_of_le hw,
    bytes_part (m := 4) (by omega) (by omega) e, List.take_take]; rfl
theorem finishes_byte (m : finishes input i p h) (p0 : 0 ≤ p.toInt) (l : p.toInt < i.data.size) (l' : (i.data.size : Int) < p.toInt + 4) (q : p'.toInt = p.toInt + 1)
    (hr : r.toBitVec = (h + conv i.data[p.toInt.toNat]! * 374761393).toBitVec.rotateLeft 11) : finishes input i p' (r * 2654435761) := by
  have he : (r * 2654435761).toBitVec = (h.toBitVec + (i.data[p.toInt.toNat]!.toBitVec).setWidth 32 * p5).rotateLeft 11 * p1 := by
    rw [UInt32.toBitVec_mul, hr, UInt32.toBitVec_add, UInt32.toBitVec_mul, conv_byte]; rfl
  unfold finishes at m ⊢
  rw [← m, he, q, show (p.toInt + 1).toNat = p.toInt.toNat + 1 by omega, tail_byte (p := p.toInt.toNat) (by rw [bytes_len]; omega) (by rw [bytes_len]; omega), bytes_getD]
theorem finishes_end (m : finishes input i p h) (l : ¬ p.toInt < i.data.size) (e1 : x = (h ^^^ h >>> 15) * 2246822519) (e2 : y = (x ^^^ x >>> 13) * 3266489917) :
    checks input (y ^^^ y >>> 16) := by
  have e : (y ^^^ y >>> 16).toBitVec = avalanche h.toBitVec := by
    rw [e2, e1]; simp only [UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, UInt32.toBitVec_mul]; rfl
  unfold finishes at m; unfold checks
  rw [← m, List.drop_of_length_le (by rw [bytes_len]; omega), show (y ^^^ y >>> 16).toNat = (y ^^^ y >>> 16).toBitVec.toNat from rfl, e]; rfl
/-- What is left after the stripes. -/
theorem left (_ : striped input p v1 v2 v3 v4) (p0 : 0 ≤ p.toInt) (l : p.toInt ≤ input.data.size) :
    (input.len - p).toInt = input.data.size - p.toInt ∧ (input.len - p - 4).toInt = input.data.size - p.toInt - 4 := by
  have := input.size_lt
  have c4 : (4 : Int64).toInt = 4 := rfl
  have a := sub64 (a := input.len) (b := p) (by rw [len64]; omega) (by rw [len64]; omega)
  rw [len64] at a
  exact ⟨a, by rw [sub64 (by omega) (by omega), a, c4]⟩
end
theorem checksumZeroGo.correct : checksumZeroGo.spec := by
  intro input
  vcgen [checksumZeroGo]
  used
  all_goals have := input.size_lt
  all_goals (try simp only [le64, lt64, len64] at *)
  all_goals consts
  all_goals (try omega)
  all_goals (try exact striped_nil)
  all_goals (try with_reducible exact finishes_short ⟪_⟫)
  all_goals have S4 := sub64 (a := input.len) (b := 4) (by rw [len64]; omega) (by rw [len64]; omega)
  all_goals have S16 := sub64 (a := input.len) (b := 16) (by rw [len64]; omega) (by rw [len64]; omega)
  all_goals rw [len64] at S4 S16
  all_goals (try have N := left ⟪striped _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try have P1 := add64 (a := ‹Int64›) (b := 1) (by omega) (by omega))
  all_goals (try have P4 := add64 (a := ‹Int64›) (b := 4) (by omega) (by omega))
  all_goals (try have P16 := add64 (a := ‹Int64›) (b := 16) (by omega) (by omega))
  all_goals (try omega)
  all_goals (try with_reducible exact finishes_end ⟪finishes _ _ ‹Int64› _⟫ (by omega) rfl rfl)
  all_goals (try with_reducible exact finishes_byte ⟪finishes _ _ ‹Int64› _⟫ (by omega) (by omega) (by omega) (by omega) ⟪_⟫)
  all_goals (try with_reducible exact finishes_word ⟪finishes _ _ ‹Int64› _⟫ (by omega) (by omega) (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try with_reducible exact finishes_long ⟪striped _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  · decide
  · have M := ⟪Int.tmod _ 16 = 0⟫
    rw [Int.tmod_eq_emod_of_nonneg (by omega)] at M ⊢; omega
  · exact striped_step ⟪striped _ _ _ _ _ _⟫ ⟪_⟫ ⟪_⟫ (by omega) (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (stripe_go ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)

/-! ### In place of the assembly -/
theorem ChecksumZero.goContract (h : ∀ input w, ChecksumZero input w = (checksumZeroGo input).map (·, w)) : ChecksumZero.spec :=
  fun input => internal.lz4block.io_triple fun r w => by
    obtain ⟨c, e, q⟩ := GoM.ok_of_triple (checksumZeroGo.correct input) r
    exact ⟨c, by rw [h, e]; rfl, q⟩
theorem update.goContract (h : ∀ v buf input w, update v buf input w = (updateGo v buf input).map (·, w)) : update.spec :=
  fun v buf input => internal.lz4block.io_triple fun r w => by
    obtain ⟨c, e, q⟩ := GoM.ok_of_triple (updateGo.correct v buf input) r
    exact ⟨c, by rw [h, e]; rfl, q⟩
end internal.xxh32
