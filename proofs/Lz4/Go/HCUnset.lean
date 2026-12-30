import Lz4.Go.HCLoop
/-! # `unset`

It zeroes each entry that compressing `src` has set, because an entry is only ever set to a position of `src` with its hash. -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option experimental.vcgen true
open Bridge (bytes bytes_len)
open HcGo (entry)
open Lz4.Hc (hashAt)
theorem blockHashHC.correct : blockHashHC.spec := by
  intro x
  vcgen [blockHashHC]
  show ((x * 2654435761) >>> 16).toNat = _
  simp [UInt32.toNat_shiftRight, UInt32.toNat_mul, Nat.shiftRight_eq_div_pow]
go_spec blockHashHC.correct
theorem bytes_at (s : Slice UInt8) (i : Nat) : ((bytes s).getD i 0).toNat = s.data[i]!.toNat := by
  by_cases h : i < s.data.size
  · simp [bytes, h]
  · simp [bytes, h]; rfl
/-- What it computes at `i` is `hashAt`. -/
theorem hash_at {src a : Slice UInt8} {x h : UInt32} {i : Nat} (z : 4 ≤ a.data.size) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[i + k]!)
    (v : x.toNat = Binary.valueOf false (a.data.toList.take 4)) (hh : hashes x h) : hashAt (bytes src) i = h.toNat := by
  have hh : h.toNat = x.toNat * 2654435761 % 4294967296 / 65536 := hh
  have t : a.data.toList.take 4 = [a.data[0]!, a.data[1]!, a.data[2]!, a.data[3]!] := by
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      have : n < 4 := by simpa using h2
      have : n < a.data.size := by omega
      match n with
      | 0 | 1 | 2 | 3 => simp [*]
  have l : Binary.valueOf false [a.data[0]!, a.data[1]!, a.data[2]!, a.data[3]!] =
      a.data[0]!.toNat + 256 * (a.data[1]!.toNat + 256 * (a.data[2]!.toNat + 256 * a.data[3]!.toNat)) := by
    simp [Binary.valueOf, Binary.leValue, Binary.beValue]; omega
  rw [hh, v, t, l, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  unfold hashAt
  simp only [bytes_at, Nat.add_zero]
theorem hashes_lt {x h : UInt32} (H : hashes x h) : h.toNat < 65536 := by have H : h.toNat = x.toNat * 2654435761 % 4294967296 / 65536 := H; omega
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {h : Slice T} {src a : Slice UInt8} {x y : UInt32} {i : Int64}
theorem conv_u32 (y : UInt32) : (conv y : Int64).toInt = y.toNat := by
  show (Int64.ofInt y.toNat).toInt = _
  have := y.toNat_lt
  rw [Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem placed_empty (u : usable (some t)) (p : placed (some t) src i) (e : (src.data.size : Int) < i.toInt + 4) : empty (some t) :=
  ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun _ k hk => (p k hk).resolve_right fun q => by have := q.2.1; have := q.2.2; rw [bytes_len] at this; omega⟩
theorem placed_step (w : HcGo.Fits T src.data.size) (p : placed (some t) src i) (i0 : 0 ≤ i.toInt) (i1 : (i + 1).toInt = i.toInt + 1)
    (l : i.toInt + 4 ≤ src.data.size) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[i.toInt.toNat + k]!) (z : 4 ≤ a.data.size)
    (v : x.toNat = Binary.valueOf false (a.data.toList.take 4)) (hh : hashes x y)
    (s : ∀ k : Nat, h.data[k]! = if k = (conv y : Int64).toInt.toNat then conv (0 : Int64) else t.hashTable.data[k]!) :
    placed (some { hashTable := h, chainTable := t.chainTable, start := t.start }) src (i + 1) := by
  have H := hash_at z e v hh
  intro k hk
  show entry h.data[k]! = 0 ∨ hashAt (bytes src) (entry h.data[k]!) = k ∧ (i + 1).toInt ≤ (entry h.data[k]! : Int) ∧ entry h.data[k]! + 4 ≤ (bytes src).length
  rw [s k, conv_u32]
  split
  · left
    have := w.1 0 (by omega)
    show (GoInteger.toGoInt (GoInteger.ofGoInt (Int64.toInt 0) : T) % 4294967296).toNat = 0
    have z0 : Int64.toInt 0 = ((0 : Nat) : Int) := by decide
    rw [z0, this]; decide
  · next n =>
    have q : entry t.hashTable.data[k]! = 0 ∨ hashAt (bytes src) (entry t.hashTable.data[k]!) = k ∧ i.toInt ≤ (entry t.hashTable.data[k]! : Int) ∧
        entry t.hashTable.data[k]! + 4 ≤ (bytes src).length := p k hk
    refine q.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, ?_, q3⟩
    rw [i1]
    have : i.toInt ≠ entry t.hashTable.data[k]! := fun c => n (by
      rw [← q1, show entry t.hashTable.data[k]! = i.toInt.toNat by omega, H]; omega)
    omega
end
theorem hcTables.unset.correct : hcTables.unset.spec := by
  intro T _ _ _ t src
  vcgen [hcTables.unset]
  tidy
  all_goals (try simp only [le64, len64] at *)
  all_goals (try with_reducible assumption)
  all_goals (try exact Int.le_refl 0)
  all_goals (try exact (⟪usable _⟫).1)
  all_goals have w := ⟪wide _ _⟫
  all_goals have Z := ⟪((Slice.data (α := UInt8) src).size : Int) ≤ 2147483647⟫
  all_goals (try exact Int.le_refl _)
  all_goals (try (show 0 ≤ ((Slice.data (α := UInt8) src).size : Int); omega))
  all_goals have c4 : (4 : Int64).toInt = 4 := rfl
  all_goals have c1 : (1 : Int64).toInt = 1 := rfl
  all_goals have I0 := ⟪0 ≤ Int64.toInt _⟫
  all_goals have I4 := add64 (a := ‹Int64›) (b := 4) (by rw [c4]; omega) (by rw [c4]; omega)
  all_goals have I5 := add64 (a := ‹Int64›) (b := 1) (by rw [c1]; omega) (by rw [c1]; omega)
  all_goals rw [c4] at I4
  all_goals rw [c1] at I5
  all_goals (try omega)
  all_goals (try have B := hashes_lt ⟪hashes _ _⟫)
  all_goals (try rw [conv_u32])
  all_goals (try omega)
  all_goals (try have U := ⟪usable (some _)⟫)
  all_goals (try (have := U.2.1; dsimp only [Option.getD_some] at this; omega))
  case vc5 =>
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (⟪usable t_1⟫).1
    exact placed_empty ⟪usable (some _)⟫ ⟪placed (some _) _ _⟫ (by omega)
  case vc14 =>
    have E : (Slice.data (α := T) _).size = _ := ⟪(Slice.data (α := T) _).size = _⟫
    exact ⟨Option.some_ne_none _, E.trans U.2.1, U.2.2.1, U.2.2.2.1, nofun⟩
  case vc13 => exact measure_down (by with_reducible assumption) (by dsimp only; omega)
  case vc15 => exact placed_step w ⟪placed (some _) _ _⟫ I0 I5 (by omega) (by with_reducible assumption) (by omega) (by with_reducible assumption) ⟪hashes _ _⟫ (by with_reducible assumption)
go_spec hcTables.unset.correct
end internal.lz4block
