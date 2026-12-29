import Go2Lean
/-! # What all proofs about Go code use -/
open Go2Lean Std.WP
namespace internal.lz4block

/-! ### Integers -/
theorem add64 {a b : Int64} (h : -2 ^ 63 ≤ a.toInt + b.toInt) (h' : a.toInt + b.toInt < 2 ^ 63) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem sub64 {a b : Int64} (h : -2 ^ 63 ≤ a.toInt - b.toInt) (h' : a.toInt - b.toInt < 2 ^ 63) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem lt64 {a b : Int64} : a < b ↔ a.toInt < b.toInt := Int64.lt_iff_toInt_lt
theorem le64 {a b : Int64} : a ≤ b ↔ a.toInt ≤ b.toInt := Int64.le_iff_toInt_le
theorem zero64 : (0 : Int64).toInt = 0 := rfl
theorem len64 (s : Slice UInt8) : s.len.toInt = s.data.size := Slice.toInt_len s
theorem pos64 {x : Int64} (h : 0 ≤ x) : 0 ≤ x.toInt := by simpa using le64.1 h

/-- A hypothesis of this form, without looking inside definitions. -/
macro "⟪" t:term "⟫" : term => `((by with_reducible assumption : $t))

/-! ### What `vcgen` leaves -/
theorem cast_nat (n : Nat) : @NatCast.natCast Int instNatCastInt n = (n : Int) := rfl
theorem ev_to {α : Type} (f : α → Nat) (a : α) (n : Nat) (s : World) : (Variant.ofMeasure (Pred := World → Prop) f).EvalsTo a n s = (f a = n) := by simp
theorem ev_below {α : Type} (f : α → Nat) (a : α) (n : Nat) (s : World) : (Variant.ofMeasure (Pred := World → Prop) f).EvalsBelow a n s = (f a < n) := by
  simp [Variant.evalsBelow_ofMeasure_nat]
end internal.lz4block
