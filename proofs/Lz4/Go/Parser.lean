import Lz4.TCB.Reader
import Lz4.Go.Bridge
import Lz4.Go.Int
import Lz4.Frame
/-! # What each method of `parser` returns -/
open Go2Lean Std.WP
namespace internal.lz4stream
variable {p q : parser} {x : UInt32}
theorem skipped_eq : parser.skipped (some p) = .ok (some { p with next := 0 }) := rfl
theorem dataRead_eq : parser.dataRead (some p) = .ok (some { p with next := 3 }) := rfl
theorem mayEnd_eq : parser.mayEnd (some p) = .ok (decide (p.next = 0 ∨ p.legacy = true ∧ (p.next = 3 ∨ p.next = 4))) := by
  unfold parser.mayEnd
  by_cases h0 : p.next = 0 <;> cases hl : p.legacy <;> by_cases h3 : p.next = 3 <;> by_cases h4 : p.next = 4 <;> simp_all [Ptr.get, bind, Except.bind, pure, Except.pure]
theorem bound_eq : internal.lz4block.CompressBlockBound 8388608 = .ok 8421520 := by rfl
theorem magic_eq : Goes (parser.magic (some p) x) q ↔
    x = 407708164 ∧ q = { p with next := 2 } ∨
    x = 407642370 ∧ q = { p with next := 3, legacy := true, most := 8421520, size := 0, Descriptor := { p.Descriptor with flags := 0 } } ∨
    x >>> 4 = 25481893 ∧ q = { p with next := 1 } := by
  unfold Goes parser.magic
  by_cases h1 : x = 407708164
  · subst h1; simp [Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm]
  by_cases h2 : x = 407642370
  · subst h2; simp [Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, bound_eq, eq_comm]
  by_cases h3 : x >>> 4 = 25481893
  · simp [h1, h2, h3, Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm]
  · simp [h1, h2, h3, pure, Except.pure, toErr]
def sizeOf (x : UInt32) : Int64 := conv (x &&& 0x7FFFFFFF)
theorem data_eq : Goes (parser.data (some p) x) q ↔ sizeOf x ≤ p.most ∧ q = { p with word := x, length := sizeOf x, next := 5 } := by
  unfold Goes parser.data DataBlockSize.size'
  by_cases h : sizeOf x ≤ p.most
  · have h' : ¬ sizeOf x > p.most := Int64.not_lt.2 h
    simp only [sizeOf] at h h' ⊢
    simp [h, h', Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm]
  · have h' : sizeOf x > p.most := Int64.not_le.1 h
    simp only [sizeOf] at h h' ⊢
    simp [h, h', Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, toErr]
theorem block_eq : Goes (parser.block (some p) x) q ↔
    if p.legacy then
      if x = 407642370 then q = p
      else if x = (conv p.size : UInt32) then q = { p with next := 4 }
      else if x = 407708164 ∨ x >>> 4 = 25481893 then Goes (parser.magic (some p) x) q
      else Goes (parser.data (some p) x) q
    else if x = 0 then q = { p with next := 6 } else Goes (parser.data (some p) x) q := by
  unfold parser.block
  cases hl : p.legacy
  · by_cases h : x = 0
    · subst h; simp [Goes, hl, Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm]
    · simp only [Goes, hl, h, Ptr.get, bind, Except.bind, pure, Except.pure, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
      cases parser.data (some p) x <;> simp [Prod.ext_iff]
  · by_cases h : x = 407642370
    · subst h; simp [Goes, hl, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm]
    by_cases h1 : x = (conv p.size : UInt32)
    · simp only [Goes, hl, h, ← h1, Ptr.get, Ptr.modify, bind, Except.bind, pure, Except.pure, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      simp [eq_comm]
    by_cases h2 : x = 407708164 ∨ x >>> 4 = 25481893
    · simp only [Goes, hl, h, h1, h2, Ptr.get, bind, Except.bind, pure, Except.pure, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      cases parser.magic (some p) x <;> simp [Prod.ext_iff]
    · simp only [Goes, hl, h, h1, h2, Ptr.get, bind, Except.bind, pure, Except.pure, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      cases parser.data (some p) x <;> simp [Prod.ext_iff]
theorem peek_false : Goes (parser.peek (some p) false) q ↔ q = { p with next := 0 } := by
  unfold Goes parser.peek; simp [Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm]
theorem peek_true : Goes (parser.peek (some p) true) q ↔ sizeOf (conv p.size) ≠ 0 ∧ Goes (parser.data (some p) (conv p.size)) q := by
  unfold parser.peek DataBlockSize.size'
  by_cases h : sizeOf (conv p.size) = 0
  · have h' := h; simp only [sizeOf] at h'
    simp [Goes, h, h', Ptr.get, bind, Except.bind, pure, Except.pure, toErr]
  · have h' := h; simp only [sizeOf] at h'
    simp only [Goes, h, h', Ptr.get, bind, Except.bind, pure, Except.pure, Bool.not_true, ite_false, Bool.false_eq_true, ne_eq, not_false_eq_true, true_and]
    cases parser.data (some p) (conv p.size) <;> simp [Prod.ext_iff]
/-- A content size that is given, and is not 0. -/
def sized (p : parser) : Prop := (p.Descriptor.flags >>> 3) &&& 1 ≠ 0 ∧ p.Descriptor.contentSize ≠ 0
theorem end_eq {want got : UInt32} : Goes (parser.end (some p) want got) q ↔ want = got ∧ (sized p → p.size = p.Descriptor.contentSize) ∧ q = { p with next := 0 } := by
  unfold Goes parser.end DescriptorFlags.Size sized
  by_cases h : want = got
  · by_cases h1 : (p.Descriptor.flags >>> 3) &&& 1 = 0 <;> by_cases h2 : p.Descriptor.contentSize = 0 <;> by_cases h3 : p.size = p.Descriptor.contentSize <;>
      simp [h, h1, h2, h3, Ptr.modify, Ptr.get, bind, Except.bind, pure, Except.pure, eq_comm, errorfW]
  · simp [h, pure, Except.pure, errorfW]
end internal.lz4stream
