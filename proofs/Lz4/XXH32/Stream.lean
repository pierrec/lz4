import Lz4.TCB.Hash
import Lz4.XXH32.Spec
/-! # xxHash-32 of data that comes in parts -/
namespace Lz4.XXH32
open Fmt.XXH32
open Lz4.Block (Byte)

/-! ### Stripes -/
/-- `v` after the stripe `x`. -/
theorem stripes_cons {x : List Byte} (h : x.length = 16) (f : Nat) (v : Lanes) (s : List Byte) : stripes (f + 1) v (x ++ s) = stripes f (stripes 1 v x).1 s := by
  match x, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
/-- The first stripe of `s`. -/
theorem stripes_split {s : List Byte} (h : 16 ≤ s.length) (f : Nat) (v : Lanes) : stripes (f + 1) v s = stripes f (stripes 1 v (s.take 16)).1 (s.drop 16) := by
  have := stripes_cons (x := s.take 16) (by rw [List.length_take]; omega) f v (s.drop 16)
  rwa [List.take_append_drop] at this
theorem stripes_rest (f : Nat) (v : Lanes) (s : List Byte) (h : s.length ≤ 16 * f + 15) : (stripes f v s).2 = s.drop (s.length - s.length % 16) := by
  induction f generalizing v s with
  | zero => rw [stripes_short (by omega), Nat.mod_eq_of_lt (by omega), Nat.sub_self]; rfl
  | succ f ih =>
    by_cases c : s.length < 16
    · rw [stripes_short c, Nat.mod_eq_of_lt c, Nat.sub_self]; rfl
    · rw [stripes_split (by omega), ih _ _ (by rw [List.length_drop]; omega), List.length_drop, List.drop_drop]; congr 1; omega
/-- All stripes of `s ++ t` are those of `s`, and then those of what is left with `t`. -/
theorem stripes_append (f : Nat) {g h : Nat} (v : Lanes) (s t : List Byte) (l : s.length ≤ 16 * f + 15) (l1 : s.length % 16 + t.length ≤ 16 * g + 15)
    (l2 : s.length + t.length ≤ 16 * h + 15) : stripes h v (s ++ t) = stripes g (stripes f v s).1 ((stripes f v s).2 ++ t) := by
  induction f generalizing v s h with
  | zero =>
    rw [stripes_short (s := s) (by omega)]
    exact stripes_fuel (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  | succ f ih =>
    by_cases c : s.length < 16
    · rw [stripes_short c]
      exact stripes_fuel (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    · obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      rw [stripes_split (s := s) (by omega), stripes_split (by rw [List.length_append]; omega), List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
      exact ih _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

/-! ### What `Write` does -/
section
variable {v v' : List (BitVec 32)} {n : Nat} {buf buf' : List Byte} {used : Int} {s t : List Byte}
/-- The lanes of the zero value do not count until `Reset` has set them. -/
def Ready (v : List (BitVec 32)) (s : List Byte) : Prop := lanesOf v = (stripes s.length start s).1
theorem holds_nil (hv : v.length = 4) (hb : buf.length = 16) : Holds v 0 buf 0 [] := ⟨⟨hv, hb⟩, rfl, rfl, rfl, fun h => absurd rfl h⟩
theorem ready_of (H : Holds v n buf used s) (h : n ≠ 0) : Ready v s := H.lanes fun e => h (by rw [H.total, e]; rfl)
theorem used_lt (H : Holds v n buf used s) : 0 ≤ used ∧ used < 16 := by rw [H.used]; omega
/-- All stripes of `s ++ t`, from what is held of `s`. -/
theorem both (H : Holds v n buf used s) (R : Ready v s) {k : Nat} (l : used.toNat + t.length ≤ 16 * k + 15) :
    stripes (s ++ t).length start (s ++ t) = stripes k (lanesOf v) (buf.take used.toNat ++ t) := by
  have u := H.used
  rw [R, show used.toNat = s.length % 16 by omega, H.buf]
  exact stripes_append _ _ _ _ (by omega) (by omega) (by rw [List.length_append]; omega)
/-- `t` does not fill `buf`. -/
theorem holds_few (H : Holds v n buf used s) (R : Ready v s) (l : used.toNat + t.length < 16) (hb : buf'.length = 16)
    (e : buf'.take (used.toNat + t.length) = buf.take used.toNat ++ t) : Holds v (n + t.length) buf' (used + t.length) (s ++ t) := by
  have u := H.used
  have B := both (t := t) (k := 0) H R (by omega)
  have m : (s ++ t).length % 16 = used.toNat + t.length := by rw [List.length_append]; omega
  refine ⟨⟨H.sizes.1, hb⟩, by rw [H.total, List.length_append], by rw [m]; omega, ?_, fun _ => ?_⟩
  · rw [m, e, B]; rfl
  · rw [B]; rfl
/-- `r` is what `update` works on: what was in `buf`, and then `t`. -/
theorem holds_many {r : List Byte} (H : Holds v n buf used s) (R : Ready v s) (e : r = buf.take used.toNat ++ t) (hv : v'.length = 4)
    (h : lanesOf v' = (stripes r.length (lanesOf v) r).1) (hb : buf'.length = 16) (d : buf'.take (r.length % 16) = r.drop (r.length - r.length % 16)) :
    Holds v' (n + t.length) buf' (r.length % 16 : Nat) (s ++ t) := by
  have u := H.used
  have L : r.length = used.toNat + t.length := by rw [e, List.length_append, List.length_take, H.sizes.2]; omega
  have B := both (t := t) (k := r.length) H R (by omega)
  rw [← e] at B
  have m : (s ++ t).length % 16 = r.length % 16 := by rw [List.length_append]; omega
  refine ⟨⟨hv, hb⟩, by rw [H.total, List.length_append], by rw [m], ?_, fun _ => by rw [B]; exact h⟩
  rw [m, d, B]; exact (stripes_rest _ _ _ (by omega)).symm
end
end Lz4.XXH32
