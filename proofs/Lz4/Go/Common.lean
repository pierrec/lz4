import internal.lz4block.lz4block_gen
/-! # What the proofs of `Fast` and of HC both use

HC does not import `Block.lean`, so a change there leaves its proofs, which take minutes, as they are. -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len vars nums16 nums32 Run Headed bytes_set)
open Fmt (b)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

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
macro "tidy" : tactic => `(tactic| (
  all_goals go_zeta
  all_goals (try simp only [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and, ev_to, ev_below, Lean.Order.CompleteLattice.ofProp_apply, Lean.Order.CompleteLattice.ofProp_prop_eq,
      same, reduceCtorEq, eq_self, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true, Slice.size, cast_nat] at *)
  all_goals (repeat' with_reducible apply And.intro)
  all_goals (try intros)
  all_goals go_split_ands
  all_goals (try subst_vars)))

theorem CompressBlockBound.correct : CompressBlockBound.spec := by
  intro n
  vcgen [CompressBlockBound]
  rename_i h
  have d : (n / 255).toInt = n.toInt / 255 := by
    rw [Int64.toInt_div, show (255 : Int64).toInt = 255 from rfl, Int.tdiv_eq_ediv_of_nonneg h.1]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  have c : (16 : Int64).toInt = 16 := rfl
  have e : (n + n / 255).toInt = n.toInt + n.toInt / 255 := by rw [add64, d] <;> rw [d] <;> omega
  show (n + n / 255 + 16).toInt = _
  rw [add64, e, c] <;> try rw [e, c]
  · simp only [Lz4.Enc.bound]; omega
  all_goals omega
go_spec CompressBlockBound.correct

/-! ### The steps that write the last literals -/
/-- `dst[:n]` is a block but for the last literals, with `src[:dl]` for its dictionary. -/
def heads (d src : Slice UInt8) (dl n anchor : Int64) : Prop := 0 ≤ n.toInt ∧ 0 ≤ anchor.toInt ∧ Headed (bytes d) (bytes src) dl.toInt.toNat n.toInt.toNat anchor.toInt.toNat

theorem conv8 (x : Int64) : (conv x : UInt8).toNat = (x.toInt % 256).toNat := by
  have h : (conv x : UInt8) = UInt8.ofInt x.toInt := rfl
  rw [h]; simp [UInt8.ofInt, UInt8.toNat_ofNat']; omega
theorem byte_small {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 256) : (conv x : UInt8).toBitVec = b x.toInt.toNat := by
  apply BitVec.eq_of_toNat_eq
  show (conv x : UInt8).toNat = _
  rw [conv8]; simp only [b, BitVec.toNat_ofNat]; omega
theorem byte_shift {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 15) : (conv (x <<< 4) : UInt8).toBitVec = b (x.toInt.toNat * 16) := by
  have all : ∀ k : Fin 15, (conv ((Int64.ofNat k) <<< 4) : UInt8).toBitVec = b (k * 16) := by decide
  have e : x = Int64.ofNat x.toInt.toNat := by
    apply Int64.toInt_inj.1; simp only [Int64.toInt_ofNat', Int64.size]; rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have := all ⟨x.toInt.toNat, by omega⟩
  rw [e]; simpa only [← e] using this

variable {d d0 dst a src : Slice UInt8} {dl n an r left i : Int64}
theorem nonneg (h : ¬ n < 0) : 0 ≤ n.toInt := by have h := mt lt64.2 h; have : ¬ n.toInt < (0 : Int) := h; omega
theorem room (h : ¬ d.len ≤ n) : n.toInt < d.data.size := by have h := mt le64.2 h; rw [len64] at h; omega

theorem short_cap (p : bounded src.len r) {q : Bool} (h : (decide (d0.len < r) && q) = true) (e : (d.data.size : Int) = d0.data.size) : shortFor d src 0 := by
  have h := lt64.1 (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1)
  have p : r.toInt = Lz4.Enc.bound src.len.toInt.toNat := p
  rw [len64] at h p
  rw [show ((src.data.size : Int)).toNat = src.data.size from rfl] at p
  show d.data.size < Lz4.Enc.bound src.data.size; omega
theorem short_valid (v : valid d src dl n an) (h : d.len ≤ n) : shortFor d src dl := by
  have h := le64.1 h; rw [len64] at h
  have := Bridge.short_core (d := bytes d) v.1 (by rw [bytes_len]; have := v.2.2.1; have := v.2.2.2; omega) (by rw [List.length_take, bytes_len]; omega)
  show d.data.size < _; simpa only [bytes_len] using this
theorem short_run (v : run d src dl n an left) (h : d.len ≤ n) : shortFor d src dl := by
  have h := le64.1 h; rw [len64] at h
  show d.data.size < _; simpa only [bytes_len] using Bridge.short_run v (by rw [bytes_len]; exact h)

theorem sn_len (h : (src.data.size : Int) < 281474976710656) : (src.len - 14).toInt = src.data.size - 14 := by
  have c : (14 : Int64).toInt = 14 := rfl
  rw [sub64, len64, c] <;> rw [len64, c] <;> omega
theorem lit_len (v : valid d src dl n an) (z : (src.data.size : Int) < 281474976710656) : (src.len - an).toInt = src.data.size - an.toInt ∧ an.toInt ≤ src.data.size := by
  have := v.2.2.1; have := v.2.2.2
  exact ⟨by rw [sub64, len64] <;> rw [len64] <;> omega, by omega⟩

theorem heads_small (v : valid d src dl n an) (n0 : 0 ≤ n.toInt) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (l : src.len - an < 15) (h : ¬ d.len ≤ n) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then conv ((src.len - an) <<< 4) else d.data[k]!)
    (e : a.data.size = d.data.size) : heads a src dl (n + 1) an := by
  have ⟨L, le⟩ := lit_len v z; have h := room h
  have l : (src.len - an).toInt < 15 := lt64.1 l
  have a0 := v.2.2.1
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  refine ⟨by omega, a0, ?_⟩
  rw [bytes_set e s, byte_shift (by omega) l, n1, L, show (n.toInt + 1).toNat = n.toInt.toNat + 1 by omega,
    show ((src.data.size : Int) - an.toInt).toNat = (bytes src).length - an.toInt.toNat by rw [bytes_len]; omega]
  exact Bridge.headed_small v.1 rfl (by rw [bytes_len]; omega) (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)

theorem heads_run (v : run d src dl n an left) (z' : (d.data.size : Int) < 281474976710656) (l : ¬ (255 ≤ left ∧ n < d.len)) (h : ¬ d.len ≤ n)
    (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then conv left else d.data[k]!) (e : a.data.size = d.data.size) : heads a src dl (n + 1) an := by
  have h := room h
  have ⟨n0, a0, l0, _⟩ := v
  have l : left.toInt < 255 := by
    apply Int.not_le.1; intro c
    exact l ⟨le64.2 c, lt64.2 (by rw [len64]; exact h)⟩
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  refine ⟨by omega, a0, ?_⟩
  rw [bytes_set e s, byte_small l0 (by omega), n1, show (n.toInt + 1).toNat = n.toInt.toNat + 1 by omega]
  exact Bridge.run_end v (by rw [bytes_len]; exact h) l

theorem run_first (v : valid d src dl n an) (n0 : 0 ≤ n.toInt) (h : ¬ d.len ≤ n) (l : ¬ src.len - an < 15) (z : (src.data.size : Int) < 281474976710656)
    (z' : (d.data.size : Int) < 281474976710656)
    (e : a.data.size = d.data.size) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then 240 else d.data[k]!) :
    run a src dl (n + 1) an (src.len - an - 15) := by
  have ⟨L, le⟩ := lit_len v z; have h := room h; have a0 := v.2.2.1
  have l := mt lt64.2 l
  have l : ¬ (src.len - an).toInt < 15 := l
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  have L1 : (src.len - an - 15).toInt = src.data.size - an.toInt - 15 := by
    have c : (15 : Int64).toInt = 15 := rfl
    rw [sub64, L, c] <;> rw [L, c] <;> omega
  have := Bridge.run_start v.1 (rfl : _ = (bytes d).take n.toInt.toNat) (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)
  show Run _ _ _ _ _ _
  rw [bytes_set e s, n1, L1]
  rw [bytes_len, show ((n.toInt.toNat + 1 : Nat) : Int) = n.toInt + 1 by omega, show ((an.toInt.toNat : Nat) : Int) = an.toInt by omega,
    show ((src.data.size - an.toInt.toNat - 15 : Nat) : Int) = src.data.size - an.toInt - 15 by omega] at this
  exact this

theorem run_next (v : run d src dl n an left) (h : n < d.len) (l : 255 ≤ left) (z' : (d.data.size : Int) < 281474976710656)
    (e : a.data.size = d.data.size) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then 255 else d.data[k]!) :
    run a src dl (n + 1) an (left - 255) := by
  have h := lt64.1 h; rw [len64] at h
  have l : 255 ≤ left.toInt := le64.1 l
  have ⟨n0, a0, l0, _⟩ := v
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  have hi := left.toInt_lt
  have l1 : (left - 255).toInt = left.toInt - 255 := sub64 (by simp; omega) (by simp; omega)
  show Run _ _ _ _ _ _
  rw [bytes_set e s, n1, l1]
  exact Bridge.run_step v (by rw [bytes_len]; exact h) l

theorem heads_sizes (v : heads d src dl n an) : n.toInt ≤ d.data.size ∧ an.toInt ≤ src.data.size := by
  obtain ⟨n0, a0, h, l, _⟩ := v
  rw [bytes_len] at l h; omega
theorem end_len (v : heads d src dl n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656) :
    (n + src.len - an).toInt = n.toInt + src.data.size - an.toInt := by
  have := heads_sizes v; have := v.1; have := v.2.1
  have e : (n + src.len).toInt = n.toInt + src.data.size := by rw [add64, len64] <;> rw [len64] <;> omega
  rw [sub64, e] <;> rw [e] <;> omega
theorem short_heads (v : heads d src dl n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (h : d.len < n + src.len - an) : shortFor d src dl := by
  have h := lt64.1 h; rw [len64, end_len v z z'] at h
  have := heads_sizes v
  show d.data.size < _; simpa only [bytes_len] using Bridge.short_headed v.2.2 (by rw [bytes_len, bytes_len]; have := v.1; have := v.2.1; omega)
theorem fits (v : heads d src dl n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (h : ¬ d.len < n + src.len - an) : n.toInt + src.data.size - an.toInt ≤ d.data.size := by
  have h := mt lt64.2 h; rw [len64, end_len v z z'] at h; omega
/-- `i` bytes of `src` from `anchor` on are in `d` at `di`, and the rest of it is `d0`. -/
def copied (d d0 src : Slice UInt8) (di anchor i : Int64) : Prop := d.data.size = d0.data.size ∧ ∀ k : Nat, d.data[k]! =
  if di.toInt ≤ k ∧ k < di.toInt + i.toInt then src.data[(anchor.toInt + k - di.toInt).toNat]! else d0.data[k]!
/-- After `copy(dst[lo:top], src[anchor:anchor+n])`, from its parts, if there is room. -/
theorem copied_of {d a part tail r src : Slice UInt8} {di lo top an n hi : Int64} (d0 : 0 ≤ di.toInt) (a0 : 0 ≤ an.toInt) (n0 : 0 ≤ n.toInt)
    (e : hi.toInt = an.toInt + n.toInt) (l : lo.toInt = di.toInt) (room : di.toInt + n.toInt ≤ top.toInt)
    (pz : (part.data.size : Int) = top.toInt - lo.toInt) (tz : (tail.data.size : Int) = hi.toInt - an.toInt)
    (tv : ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (pv : ∀ k : Nat, k < part.data.size → part.data[k]! = d.data[lo.toInt.toNat + k]!)
    (rv : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (av : ∀ k : Nat, a.data[k]! = if lo.toInt.toNat ≤ k ∧ k < top.toInt.toNat then r.data[k - lo.toInt.toNat]! else d.data[k]!)
    (az : a.data.size = d.data.size) : copied a d src di an n := by
  rw [l] at pz pv av
  refine ⟨az, fun k => ?_⟩
  rw [av]
  by_cases c : di.toInt ≤ k ∧ k < di.toInt + n.toInt
  · rw [ite_eq_left c, ite_eq_left (by omega), rv _ (by omega), ite_eq_left (by omega), tv _ (by omega)]; congr 1; omega
  · rw [ite_eq_right c]
    by_cases q : di.toInt.toNat ≤ k ∧ k < top.toInt.toNat
    · rw [ite_eq_left q, rv _ (by omega), ite_eq_right (by omega), pv _ (by omega)]; congr 1; omega
    · rw [ite_eq_right q]
/-- After `copy(dst[di:top], src[anchor:])`, from its parts. `Fast` and HC have one `top` each. -/
theorem block_copy {part tail r : Slice UInt8} {top : Int64} (v : heads d src dl n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (h : ¬ d.len < n + src.len - an) (n1 : 0 < n.toInt) (t : top = n + src.len - an ∨ top = d.len)
    (pz : (part.data.size : Int) = top.toInt - n.toInt) (tz : (tail.data.size : Int) = src.len.toInt - an.toInt)
    (hi : i.toInt = ((min part.data.size tail.data.size : Nat) : Int))
    (pv : ∀ k : Nat, k < part.data.size → part.data[k]! = d.data[n.toInt.toNat + k]!)
    (tv : ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (rv : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (av : ∀ k : Nat, a.data[k]! = if n.toInt.toNat ≤ k ∧ k < top.toInt.toNat then r.data[k - n.toInt.toNat]! else d.data[k]!)
    (az : a.data.size = d.data.size) :
    blockFor a src dl (n + i) ∧ 0 < (n + i).toInt := by
  have f := fits v z z' h; have ⟨s1, s2⟩ := heads_sizes v; have a0 := v.2.1
  have L := len64 src
  have T : n.toInt + src.data.size - an.toInt ≤ top.toInt := by
    rcases t with rfl | rfl
    · rw [end_len v z z']; omega
    · rw [len64]; exact f
  have l : (src.len - an).toInt = src.data.size - an.toInt := by rw [sub64, L] <;> rw [L] <;> omega
  have hi : i.toInt = src.data.size - an.toInt := by omega
  have e : (n + i).toInt = n.toInt + (src.data.size - an.toInt) := by rw [add64, hi] <;> rw [hi] <;> omega
  have C := copied_of (n := src.len - an) (hi := src.len) (lo := n) (top := top) (by omega) a0 (by omega) (by omega) rfl (by omega) pz tz tv pv rv av az
  refine ⟨⟨?_, by rw [e, az]; omega⟩, by omega⟩
  rw [e, show (n.toInt + (src.data.size - an.toInt)).toNat = n.toInt.toNat + ((bytes src).length - an.toInt.toNat) by rw [bytes_len]; omega]
  apply Bridge.headed_block v.2.2
  rw [bytes_len]
  refine Bridge.bytes_copied az (by omega) (by omega) fun k => ?_
  rw [C.2, l]
  by_cases c : n.toInt ≤ k ∧ (k : Int) < n.toInt + (src.data.size - an.toInt)
  · rw [ite_eq_left c, ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right c, ite_eq_right (by omega)]
theorem valid_start (h : 0 ≤ dl.toInt) (h' : dl.toInt ≤ src.data.size) : valid d src dl 0 dl := ⟨by simpa using Lz4.Enc.Seqs.nil, Int.natCast_nonneg _, h, h'⟩
theorem valid_zero : valid d src 0 0 0 := valid_start (by decide) (Int.natCast_nonneg _)
theorem heads_bounds (v : heads d src dl n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656) :
    0 ≤ n.toInt ∧ 0 ≤ an.toInt ∧ an.toInt ≤ src.len.toInt ∧ (n + src.len - an).toInt = n.toInt + src.data.size - an.toInt ∧ n.toInt ≤ (n + src.len - an).toInt := by
  have := heads_sizes v; have e := end_len v z z'
  refine ⟨v.1, v.2.1, by rw [len64]; exact this.2, e, by omega⟩
theorem left_down (l : 255 ≤ left) : (left - 255).toInt.toNat < left.toInt.toNat := by
  have l : 255 ≤ left.toInt := le64.1 l
  have := left.toInt_lt
  have : (left - 255).toInt = left.toInt - 255 := sub64 (by simp; omega) (by simp; omega)
  omega
theorem succ_pos (n0 : 0 ≤ n.toInt) (h : ¬ d.len ≤ n) (z' : (d.data.size : Int) < 281474976710656) : 0 < (n + 1).toInt := by
  have := room h
  have e : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  omega
end internal.lz4block
