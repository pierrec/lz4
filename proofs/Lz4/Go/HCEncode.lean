import Lz4.Go.Block
/-! # HC, up to `encodeHC`: the Go functions that work on single matches, and the one that writes them -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option maxHeartbeats 64000000
set_option experimental.vcgen true
theorem lt32 {a b : Int32} : a < b ↔ a.toInt < b.toInt := Int32.lt_iff_toInt_lt
theorem add32 {a b : Int32} (h : -2 ^ 31 ≤ a.toInt + b.toInt) (h' : a.toInt + b.toInt < 2 ^ 31) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem sub32 {a b : Int32} (h : -2 ^ 31 ≤ a.toInt - b.toInt) (h' : a.toInt - b.toInt < 2 ^ 31) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem min32 (a b : Int32) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  by_cases c : a ≤ b
  · rw [ite_eq_left c]; have := Int32.le_iff_toInt_le.1 c; omega
  · rw [ite_eq_right c]; have := mt Int32.le_iff_toInt_le.2 c; omega
theorem num32 : (18 : Int32).toInt = 18 ∧ (4 : Int32).toInt = 4 ∧ (0 : Int32).toInt = 0 ∧ (3 : Int32).toInt = 3 := by decide

theorem hcSeq.end.correct : hcSeq.«end».spec := by
  intro m
  vcgen [hcSeq.«end»]
  rw [conv_int32_int64, add32] <;> omega
go_spec hcSeq.end.correct
theorem hcSeq.until.correct : hcSeq.«until».spec := by
  intro m pos
  vcgen [hcSeq.«until»]
  have := m.pos.toInt_lt; have := pos.toInt_lt
  show (m.pos.toInt, (min m.mLen (pos - m.pos)).toInt, m.offset.toInt) = _
  rw [min32, sub32] <;> omega
go_spec hcSeq.until.correct
open Lz4.Hc in
theorem after_eq {m m1 r : hcSeq} (p : 0 ≤ m1.pos.toInt) (q : m1.pos.toInt ≤ m.pos.toInt) (l : 4 ≤ m.mLen.toInt)
    (l1 : 4 ≤ m1.mLen.toInt) (o : r.offset = m.offset)
    (e : if m.pos.toInt - m1.pos.toInt < 18 ∧ 0 < min (min m1.mLen.toInt 18) (m.pos.toInt - m1.pos.toInt + m.mLen.toInt - 4) - (m.pos.toInt - m1.pos.toInt) then
        r.pos.toInt = m.pos.toInt + (min (min m1.mLen.toInt 18) (m.pos.toInt - m1.pos.toInt + m.mLen.toInt - 4) - (m.pos.toInt - m1.pos.toInt)) ∧
        r.mLen.toInt = m.mLen.toInt - (min (min m1.mLen.toInt 18) (m.pos.toInt - m1.pos.toInt + m.mLen.toInt - 4) - (m.pos.toInt - m1.pos.toInt))
      else r.pos.toInt = m.pos.toInt ∧ r.mLen.toInt = m.mLen.toInt) : isAfter m m1 r := by
  have o : r.offset.toInt = m.offset.toInt := by rw [o]
  show _ = _ ∧ 0 ≤ r.pos.toInt ∧ 0 ≤ r.mLen.toInt ∧ r.offset.toInt = m.offset.toInt
  have x : (⟨r.pos.toInt.toNat, r.mLen.toInt.toNat, r.offset.toInt.toNat⟩ : Match) =
      Match.after ⟨m.pos.toInt.toNat, m.mLen.toInt.toNat, m.offset.toInt.toNat⟩ ⟨m1.pos.toInt.toNat, m1.mLen.toInt.toNat, m1.offset.toInt.toNat⟩ := by
    unfold Match.after
    dsimp only
    split at e
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rw [o]; congr 1 <;> omega
    · by_cases c : m.pos.toInt - m1.pos.toInt < 18
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; rw [o, e.1, e.2]
      · rw [ite_eq_right (by omega)]; rw [o, e.1, e.2]
  refine ⟨x, ?_, ?_, o⟩ <;> split at e <;> omega
theorem hcSeq.after.correct : hcSeq.after.spec := by
  intro m m1
  vcgen [hcSeq.after]
  all_goals go_split_ands
  all_goals have ⟨c18, c4, c0, _⟩ := num32
  all_goals have b := m1.mLen.toInt_lt
  all_goals have g : (m.pos - m1.pos).toInt = m.pos.toInt - m1.pos.toInt := sub32 (by omega) (by omega)
  all_goals have s : (m.pos - m1.pos + m.mLen).toInt = m.pos.toInt - m1.pos.toInt + m.mLen.toInt := by rw [add32, g] <;> rw [g] <;> omega
  all_goals have s4 : (m.pos - m1.pos + m.mLen - 4).toInt = m.pos.toInt - m1.pos.toInt + m.mLen.toInt - 4 := by rw [sub32, s, c4] <;> rw [s, c4] <;> omega
  all_goals have n := min32 (min m1.mLen 18) (m.pos - m1.pos + m.mLen - 4)
  all_goals rw [min32 m1.mLen 18, s4, c18] at n
  all_goals have D : (min (min m1.mLen 18) (m.pos - m1.pos + m.mLen - 4) - (m.pos - m1.pos)).toInt = _ := sub32 (by rw [n, g]; omega) (by rw [n, g]; omega)
  all_goals rw [n, g] at D
  case vc3 =>
    have h := mt lt32.2 ⟪¬ _ < (18 : Int32)⟫
    replace h : ¬ (m.pos - m1.pos).toInt < (18 : Int32).toInt := h
    rw [g, c18] at h
    exact after_eq (by omega) (by omega) (by omega) (by omega) rfl (by rw [ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩)
  all_goals have h := lt32.1 ⟪_ < (18 : Int32)⟫
  all_goals replace h : (m.pos - m1.pos).toInt < (18 : Int32).toInt := h
  all_goals rw [g, c18] at h
  case vc2 =>
    have h' := mt lt32.2 ⟪¬ (0 : Int32) < _⟫
    replace h' : ¬ (0 : Int32).toInt < (min (min m1.mLen 18) (m.pos - m1.pos + m.mLen - 4) - (m.pos - m1.pos)).toInt := h'
    rw [D, c0] at h'
    exact after_eq (by omega) (by omega) (by omega) (by omega) rfl (by rw [ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩)
  case vc1 =>
    have h' := lt32.1 ⟪(0 : Int32) < _⟫
    replace h' : (0 : Int32).toInt < (min (min m1.mLen 18) (m.pos - m1.pos + m.mLen - 4) - (m.pos - m1.pos)).toInt := h'
    rw [D, c0] at h'
    refine after_eq (by omega) (by omega) (by omega) (by omega) rfl (by
      rw [ite_eq_left (by omega)]
      refine ⟨?_, ?_⟩
      · show (m.pos + (min (min m1.mLen 18) (m.pos - m1.pos + m.mLen - 4) - (m.pos - m1.pos))).toInt = _
        rw [add32, D] <;> rw [D] <;> omega
      · show (m.mLen - (min (min m1.mLen 18) (m.pos - m1.pos + m.mLen - 4) - (m.pos - m1.pos))).toInt = _
        rw [sub32, D] <;> rw [D] <;> omega)
go_spec hcSeq.after.correct
theorem finds_one {src : Slice UInt8} {seqs : Slice hcSeq} {n low longest nxt : Int64} (h : finds src seqs n low longest nxt) (z : (seqs.data.size : Int) = 1)
    (n0 : ¬ n = 0) (n1 : 0 ≤ n.toInt) (n2 : n.toInt ≤ seqs.data.size) : found src seqs.data[(Int64.toInt 0).toNat]! low longest nxt := by
  have L : (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).length = 1 := by rw [List.length_map, Array.length_toList]; omega
  have n0 : ¬ n.toInt = 0 := fun c => n0 (Int64.toInt_inj.1 c)
  have h : HcGo.Finds _ _ _ _ _ _ := h
  rw [show n.toInt.toNat = 1 by omega, List.take_of_length_le (by omega), show seqs.data.size = 1 by omega] at h
  have h := h.one L (by omega)
  rw [List.getElem_map, Array.getElem_toList] at h
  show HcGo.One _ _ _ _ _
  rw [show (Int64.toInt 0).toNat = 0 from rfl, getElem!_pos seqs.data 0 (by omega)]
  exact h
theorem hcTables.longer.correct : hcTables.longer.spec := by
  intro T _ _ _ t src seqs start si low sn longest depth
  vcgen [hcTables.longer]
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_prop_eq_and] at *)
  all_goals (try simp only [same] at *)
  all_goals go_split_ands
  all_goals (try simp only [le64] at *)
  all_goals (try simp only [cast_nat] at *)
  all_goals have ⟨_, _, _, _⟩ := num32
  all_goals have : (0 : Int64).toInt = 0 := rfl
  all_goals first
    | with_reducible assumption
    | omega
    | exact absurd rfl ⟪¬ Int32.toInt 0 = 0⟫
    | (have F := ⟪finds _ _ _ _ _ _⟫; have Z : _ = _ := ⟪((Slice.data (α := hcSeq) _).size : Int) = (Slice.data (α := hcSeq) _).size⟫; exact finds_one F (Z.trans ⟪_⟫) ⟪¬ _ = (0 : Int64)⟫ (by omega) (by omega))
go_spec hcTables.longer.correct
/-! `a[i]` and `a[i] = v` in a function that may panic: if they return, `i` was in range, and `C` has to hold if it was not. -/
theorem get_may {α : Type} [Inhabited α] (a : Slice α) (i : Int64) (C : Prop) :
    ⦃ ¬ (0 ≤ i.toInt ∧ i.toInt < a.data.size) → C ⦄ a.get i ⦃ fun r => (0 ≤ i.toInt ∧ i.toInt < a.data.size) ∧ r = a.data[i.toInt.toNat]!; GoError.onPanic C ⦄ :=
  Triple.intro fun c => (Slice.get_panics a i _ (GoError.onPanic C)).le_wp ⟨fun h => ⟨h, rfl⟩, c⟩
theorem set_may {α : Type} [Inhabited α] (a : Slice α) (i : Int64) (v : α) (C : Prop) :
    ⦃ ¬ (0 ≤ i.toInt ∧ i.toInt < a.data.size) → C ⦄ a.set i v ⦃ fun r => (0 ≤ i.toInt ∧ i.toInt < a.data.size) ∧ r.data.size = a.data.size ∧
      ∀ k : Nat, r.data[k]! = if k = i.toInt.toNat then v else a.data[k]!; GoError.onPanic C ⦄ :=
  Triple.intro fun c => (Slice.set_panics a i v _ (GoError.onPanic C)).le_wp ⟨fun h _ e => ⟨h, e⟩, c⟩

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
open Bridge (bytes bytes_len bytes_set)
open Fmt (b nib)
/-! What the steps of `encodeHC` do to go2lean's slices. -/
/-! ### The token -/
theorem nibs {l m : Nat} {v w : UInt8} (hv : v = UInt8.ofNat (nib m)) (hw : w = UInt8.ofNat (nib l * 16)) :
    (v ||| w).toBitVec = b (nib l * 16 + nib m) := by
  have all : ∀ x y : Fin 16, (UInt8.ofNat y ||| UInt8.ofNat (x * 16)).toBitVec = b (x * 16 + y) := by decide
  subst hv hw
  exact all ⟨nib l, by simp only [nib]; omega⟩ ⟨nib m, by simp only [nib]; omega⟩
theorem low_small {m : Int64} (h0 : 0 ≤ m.toInt) (h : m < 15) : (conv m : UInt8) = UInt8.ofNat (nib m.toInt.toNat) := by
  have h : m.toInt < 15 := lt64.1 h
  apply UInt8.toNat_inj.1; rw [conv8]; simp only [nib, UInt8.toNat_ofNat']; omega
theorem low_big {m : Int64} (h : ¬ m < 15) : (15 : UInt8) = UInt8.ofNat (nib m.toInt.toNat) := by
  have h : ¬ m.toInt < 15 := fun c => h (lt64.2 c)
  rw [show nib m.toInt.toNat = 15 by simp only [nib]; omega]; rfl
theorem high_small {l : Int64} (h0 : 0 ≤ l.toInt) (h : l < 15) : (conv (l <<< 4) : UInt8) = UInt8.ofNat (nib l.toInt.toNat * 16) := by
  have h : l.toInt < 15 := lt64.1 h
  apply UInt8.toBitVec_inj.1; rw [byte_shift h0 h, show nib l.toInt.toNat = l.toInt.toNat by simp only [nib]; omega]; rfl
theorem high_big {l : Int64} (h : ¬ l < 15) : (240 : UInt8) = UInt8.ofNat (nib l.toInt.toNat * 16) := by
  have h : ¬ l.toInt < 15 := fun c => h (lt64.2 c)
  rw [show nib l.toInt.toNat = 15 by simp only [nib]; omega]; rfl
/-- Two stores at `n`: the second adds to the first. -/
theorem token {d a c : Slice UInt8} {n : Nat} {v w t : UInt8} (e1 : a.data.size = d.data.size)
    (s1 : ∀ k : Nat, a.data[k]! = if k = n then v else d.data[k]!) (ht : t = a.data[n]!) (e2 : c.data.size = a.data.size)
    (s2 : ∀ k : Nat, c.data[k]! = if k = n then t ||| w else a.data[k]!) : bytes c = (bytes d).set n (v ||| w).toBitVec := by
  have ht : t = v := by rw [ht, s1, ite_eq_left rfl]
  subst ht
  rw [bytes_set e2 s2, bytes_set e1 s1, List.set_set]

/-- A loop's measure went down. -/
theorem measure_down {α : Type} {f : α → Nat} {a b : α} {m : Nat} (h : (Variant.ofMeasure (Pred := Prop) f).EvalsTo a m) (l : f b < f a) :
    (Variant.ofMeasure (Pred := Prop) f).EvalsBelow b m := by
  have h : f a = m := by simpa [Variant.evalsTo_ofMeasure] using h
  subst h
  rw [Variant.evalsBelow_ofMeasure_nat]; simpa using l

/-! ### The match that it encodes -/
def triple (s : hcSeq) : Int × Int × Int := (s.pos.toInt, s.mLen.toInt, s.offset.toInt)
theorem cur {d src : Slice UInt8} {seqs : Slice hcSeq} {di an i a0 : Int64} {s : hcSeq}
    (T : ∀ k : Int, k = i.toInt → todo d src seqs di an (Int64.ofInt k) a0) (hi : 0 ≤ i.toInt ∧ i.toInt < seqs.data.size)
    (e : s = seqs.data[i.toInt.toNat]!) :
    todo d src seqs di an i a0 ∧ HcGo.Pos (triple s) ∧ an.toInt.toNat ≤ (HcGo.M (triple s)).pos ∧ (HcGo.M (triple s)).Ok (bytes src) := by
  have T : todo d src seqs di an i a0 := by simpa using T _ rfl
  have l : i.toInt.toNat < (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).length := by rw [List.length_map, Array.length_toList]; omega
  have ⟨p, a, o, _⟩ := HcGo.Todo.next T.1 l
  have g : (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt))[i.toInt.toNat] = triple s := by
    subst e; rw [getElem!_pos seqs.data _ (by omega)]; simp [triple]
  rw [g] at p a o
  exact ⟨T, p, a, o⟩

/-! ### Its numbers -/
theorem lens {src : Slice UInt8} {s : hcSeq} {an : Int64} (a0 : 0 ≤ an.toInt) (p : HcGo.Pos (triple s))
    (le : an.toInt.toNat ≤ (HcGo.M (triple s)).pos) (o : (HcGo.M (triple s)).Ok (bytes src)) :
    (conv s.pos - an : Int64).toInt = s.pos.toInt - an.toInt ∧ (conv s.mLen - 4 : Int64).toInt = s.mLen.toInt - 4 ∧ an.toInt ≤ s.pos.toInt ∧
      4 ≤ s.mLen.toInt ∧ 0 ≤ s.pos.toInt ∧ s.pos.toInt + s.mLen.toInt + 5 ≤ src.data.size ∧ (conv s.pos + conv s.mLen : Int64).toInt = s.pos.toInt + s.mLen.toInt := by
  obtain ⟨p0, p1, _⟩ := p
  have p0 : 0 ≤ s.pos.toInt := p0
  have p1 : 0 ≤ s.mLen.toInt := p1
  have o1 : 4 ≤ s.mLen.toInt.toNat := o.len
  have o2 : s.pos.toInt.toNat + s.mLen.toInt.toNat + 5 ≤ (bytes src).length := o.end_
  have le : an.toInt.toNat ≤ s.pos.toInt.toNat := le
  rw [bytes_len] at o2
  have h1 := s.pos.toInt_lt; have h2 := s.mLen.toInt_lt
  have c4 : (4 : Int64).toInt = 4 := rfl
  refine ⟨?_, ?_, by omega, by omega, p0, by omega, ?_⟩
  · rw [sub64, conv_int32_int64] <;> rw [conv_int32_int64] <;> omega
  · rw [sub64, conv_int32_int64, c4] <;> rw [conv_int32_int64, c4] <;> omega
  · rw [add64, conv_int32_int64, conv_int32_int64] <;> rw [conv_int32_int64, conv_int32_int64] <;> omega

/-! ### The literals and the offset -/
theorem bytes_piece {d d' s : Slice UInt8} {n a l : Nat} (z : d'.data.size = d.data.size) (hn : n + l ≤ d.data.size) (ha : a + l ≤ s.data.size)
    (h : ∀ k : Nat, d'.data[k]! = if n ≤ k ∧ k < n + l then s.data[a + k - n]! else d.data[k]!) :
    (bytes d').take (n + l) = (bytes d).take n ++ Lz4.Enc.piece (bytes s) a l := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_append, List.length_take, bytes_len, Nat.min_eq_left (by omega), List.getElem?_take, Lz4.Enc.piece,
    List.getElem?_take, List.getElem?_drop, Bridge.getD_at, Bridge.getD_at, Bridge.getD_at, h, z]
  by_cases c : k < n
  · simp [c, show k < n + l by omega, show ¬ n ≤ k by omega]
  · by_cases e : k < n + l
    · simp [c, e, show n ≤ k by omega, show k < d.data.size by omega, show a + (k - n) < s.data.size by omega, show k - n < l by omega,
        show a + k - n = a + (k - n) by omega]
    · simp [c, e, show ¬ k - n < l by omega]
theorem conv32 (x : Int32) : (conv x : UInt8).toNat = (x.toInt % 256).toNat := by
  have h : (conv x : UInt8) = UInt8.ofInt x.toInt := rfl
  rw [h]; simp [UInt8.ofInt, UInt8.toNat_ofNat']; omega
theorem off_low {x : Int32} (h : 0 ≤ x.toInt) : (conv x : UInt8).toBitVec = b (x.toInt.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  show (conv x : UInt8).toNat = _
  rw [conv32]; simp only [b, BitVec.toNat_ofNat]; omega
theorem shr8 (x : Int32) : (x >>> 8).toInt = x.toInt / 256 := by
  show (x.toBitVec.sshiftRight' ((8 : Int32).toBitVec.smod 32)).toInt = _
  rw [show (8 : Int32).toBitVec.smod 32 = 8#32 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
theorem off_high {x : Int32} (h : 0 ≤ x.toInt) (l : x.toInt ≤ 65535) : (conv (x >>> 8) : UInt8).toBitVec = b (x.toInt.toNat / 256) := by
  apply BitVec.eq_of_toNat_eq
  show (conv (x >>> 8) : UInt8).toNat = _
  rw [conv32, shr8]; simp only [b, BitVec.toNat_ofNat]; omega

/-- `c` is `d` with `v` at `n`. -/
abbrev St (c d : Slice UInt8) (n : Int64) (v : UInt8) : Prop :=
  (0 ≤ n.toInt ∧ n.toInt < d.data.size) ∧ c.data.size = d.data.size ∧ ∀ k : Nat, c.data[k]! = if k = n.toInt.toNat then v else d.data[k]!
/-- Where the literals and the offset are. -/
theorem places {q L : Int64} (q0 : 0 ≤ q.toInt) (L0 : 0 ≤ L.toInt) (h : q.toInt < 281474976710656) (h' : L.toInt < 281474976710656) :
    (q + (L + 2)).toInt = q.toInt + L.toInt + 2 ∧ (q + (L + 2) - 2).toInt = q.toInt + L.toInt ∧ (q + (L + 2) - 1).toInt = q.toInt + L.toInt + 1 ∧
      (q + (L + 2) - 2 - L).toInt = q.toInt := by
  have c2 : (2 : Int64).toInt = 2 := rfl
  have c1 : (1 : Int64).toInt = 1 := rfl
  have e0 : (L + 2).toInt = L.toInt + 2 := by rw [add64, c2] <;> rw [c2] <;> omega
  have e2 : (q + (L + 2)).toInt = q.toInt + L.toInt + 2 := by rw [add64, e0] <;> (try rw [e0]) <;> omega
  have e3 : (q + (L + 2) - 2).toInt = q.toInt + L.toInt := by rw [sub64, e2, c2] <;> (try rw [e2, c2]) <;> omega
  exact ⟨e2, e3, by rw [sub64, e2, c1] <;> (try rw [e2, c1]) <;> omega, by rw [sub64, e3] <;> (try rw [e3]) <;> omega⟩
theorem set_same {a : Slice UInt8} {n : Nat} {v : UInt8} (h : a.data[n]! = v) : (bytes a).set n v.toBitVec = bytes a :=
  (bytes_set rfl fun k => by split <;> simp_all).symm
theorem pre_of {c a o1 o2 src : Slice UInt8} {s : hcSeq} {q an : Int64} (z : (src.data.size : Int) < 281474976710656)
    (z' : (c.data.size : Int) < 281474976710656) (a0 : 0 ≤ an.toInt) (p : HcGo.Pos (triple s))
    (le : an.toInt.toNat ≤ (HcGo.M (triple s)).pos) (o : (HcGo.M (triple s)).Ok (bytes src)) (q0 : 0 ≤ q.toInt)
    (H : HcGo.Head (bytes c) (bytes src) q.toInt.toNat an.toInt.toNat (conv s.pos - an : Int64).toInt.toNat (conv s.mLen - 4 : Int64).toInt.toNat)
    (b1 : St o1 c (q + (conv s.pos - an + 2) - 2) (conv s.offset)) (b2 : St o2 o1 (q + (conv s.pos - an + 2) - 1) (conv (s.offset >>> 8)))
    (C : copied a o2 src q an (conv s.pos - an)) :
    HcGo.Pre ((bytes a).take (q + (conv s.pos - an + 2)).toInt.toNat) (bytes src) (HcGo.M (triple s)) ∧
      0 ≤ (q + (conv s.pos - an + 2)).toInt ∧ (q + (conv s.pos - an + 2)).toInt ≤ a.data.size ∧ a.data.size = c.data.size := by
  obtain ⟨lL, mL, l1, l2, l3, l4, _⟩ := lens a0 p le o
  have h := H.1; rw [bytes_len] at h
  generalize hL : (conv s.pos - an : Int64) = L at *
  obtain ⟨e2, e3, e4, _⟩ := places (L := L) q0 (by omega) (by omega) (by omega)
  obtain ⟨r1, z1, s1⟩ := b1
  obtain ⟨r2, z2, s2⟩ := b2
  rw [e3] at r1 s1; rw [e4] at r2 s2
  have f0 : 0 ≤ s.offset.toInt := p.2.2
  have f1 : s.offset.toInt.toNat ≤ 65535 := o.off2
  have P : (HcGo.M (triple s)).pos = s.pos.toInt.toNat := rfl
  have N : (HcGo.M (triple s)).len = s.mLen.toInt.toNat := rfl
  have F : (HcGo.M (triple s)).off = s.offset.toInt.toNat := rfl
  have lp : L.toInt.toNat = (HcGo.M (triple s)).pos - an.toInt.toNat := by rw [P]; omega
  have mp : (conv s.mLen - 4 : Int64).toInt.toNat = (HcGo.M (triple s)).len - 4 := by rw [N]; omega
  rw [lp, mp] at H
  have C1 := C.1
  have K : (bytes a).take (q.toInt.toNat + L.toInt.toNat) = (bytes c).take q.toInt.toNat ++ Lz4.Enc.piece (bytes src) an.toInt.toNat L.toInt.toNat := by
    rw [show (bytes c).take q.toInt.toNat = (bytes o2).take q.toInt.toNat by
      rw [bytes_set z2 s2, bytes_set z1 s1, List.take_set_of_le (by omega), List.take_set_of_le (by omega)]]
    refine bytes_piece C.1 (by omega) (by omega) fun k => ?_
    rw [C.2]
    by_cases x : q.toInt ≤ k ∧ (k : Int) < q.toInt + L.toInt
    · rw [ite_eq_left x, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right x, ite_eq_right (by omega)]
  rw [lp] at K
  have R := HcGo.head_pre H le o K (by rw [bytes_len, ← lp]; omega)
  refine ⟨?_, by omega, by omega, by omega⟩
  rw [← lp, F, ← off_low f0, ← off_high f0 (by omega)] at R
  rw [set_same (by rw [C.2, ite_eq_right (by omega), s2, ite_eq_right (by omega), s1, ite_eq_left (by omega)]),
    set_same (by rw [C.2, ite_eq_right (by omega), s2, ite_eq_left (by omega)])] at R
  rw [e2, show (q.toInt + L.toInt + 2).toNat = q.toInt.toNat + L.toInt.toNat + 2 by omega]
  exact R

/-- One more match is in `o`. -/
theorem turn {dst d o src : Slice UInt8} {seqs : Slice hcSeq} {di an i q a0 : Int64} {s : hcSeq} {mb : Nat}
    (T : todo d src seqs di an i a0) (p : HcGo.Pos (triple s)) (le : an.toInt.toNat ≤ (HcGo.M (triple s)).pos) (k : (HcGo.M (triple s)).Ok (bytes src))
    (hi : 0 ≤ i.toInt ∧ i.toInt < seqs.data.size) (e : s = seqs.data[i.toInt.toNat]!)
    (E : (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 × Int64 => (seqs.len.toInt - x.2.2.2.toInt).toNat).EvalsTo (d, di, an, i) mb)
    (z : (o.data.size : Int) = dst.data.size) (q0 : 0 ≤ q.toInt) (ql : q.toInt ≤ o.data.size)
    (S : Lz4.Enc.Seqs (bytes src) ((bytes o).take q.toInt.toNat) ((HcGo.M (triple s)).pos + (HcGo.M (triple s)).len)) :
    (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 × Int64 => (seqs.len.toInt - x.2.2.2.toInt).toNat).EvalsBelow
        (o, q, conv s.pos + conv s.mLen, i + 1) mb ∧
      (0 ≤ (i + 1).toInt ∧ (i + 1).toInt ≤ seqs.len.toInt) ∧ (seqs.data.size : Int) = seqs.len.toInt ∧ ((o.data.size : Int) = dst.data.size ∧ True) ∧
        (∀ k : Int, k = (i + 1).toInt → todo o src seqs q (conv s.pos + conv s.mLen) (Int64.ofInt k) a0) ∧ (false = true → ¬ i + 1 < seqs.len) := by
  have N : seqs.len.toInt = seqs.data.size := Slice.toInt_len seqs
  have B := seqs.len.toInt_lt
  obtain ⟨_, _, _, _, p0, _, A⟩ := lens T.1.1.2.1 p le k
  have p1 : 0 ≤ s.mLen.toInt := p.2.1
  have n1 : (i + 1).toInt = i.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  refine ⟨measure_down E (by dsimp only; omega), by omega, N.symm, ⟨z, trivial⟩, fun k hk => ?_, nofun⟩
  subst hk
  rw [Int64.ofInt_toInt]
  have l : i.toInt.toNat < (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).length := by rw [List.length_map, Array.length_toList]; omega
  have g : (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt))[i.toInt.toNat] = triple s := by
    subst e; rw [getElem!_pos seqs.data _ (by omega)]; simp [triple]
  have E := HcGo.End.step (a' := a0.toInt) l
  rw [g] at E
  show HcGo.Todo _ _ _ _ _ _ ∧ _ = _
  rw [n1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, E]
  refine ⟨?_, A⟩
  refine HcGo.Todo.step T.1 l ⟨q0, by omega, by rw [bytes_len]; exact ql, ?_⟩ (by rw [g, A]; rfl)
  rw [A, show (s.pos.toInt + s.mLen.toInt).toNat = (HcGo.M (triple s)).pos + (HcGo.M (triple s)).len by simp only [HcGo.M, triple]; omega]
  exact S

/-! One turn of `encodeHC`'s loop, step by step. -/
/-- What a turn starts from. -/
structure Cx (d dst src : Slice UInt8) (seqs : Slice hcSeq) (di an i f : Int64) (s : hcSeq) : Prop where
  zs : (src.data.size : Int) < 281474976710656
  zd : (dst.data.size : Int) < 281474976710656
  z : (d.data.size : Int) = dst.data.size
  T : todo d src seqs di an i f
  p : HcGo.Pos (triple s)
  le : an.toInt.toNat ≤ (HcGo.M (triple s)).pos
  o : (HcGo.M (triple s)).Ok (bytes src)
  hi : 0 ≤ i.toInt ∧ i.toInt < seqs.data.size
  e : s = seqs.data[i.toInt.toNat]!
  d0 : 0 ≤ di.toInt
  a0 : 0 ≤ an.toInt
  dl : di.toInt ≤ d.data.size
  S : Lz4.Enc.Seqs (bytes src) ((bytes d).take di.toInt.toNat) an.toInt.toNat
  L : (conv s.pos - an : Int64).toInt = s.pos.toInt - an.toInt
  M : (conv s.mLen - 4 : Int64).toInt = s.mLen.toInt - 4
  l1 : an.toInt ≤ s.pos.toInt
  l2 : 4 ≤ s.mLen.toInt
  l3 : s.pos.toInt + s.mLen.toInt + 5 ≤ src.data.size
abbrev Gt (t : UInt8) (d : Slice UInt8) (n : Int64) : Prop := (0 ≤ n.toInt ∧ n.toInt < d.data.size) ∧ t = d.data[n.toInt.toNat]!
/-- The token and the length of the literals are in `c[:q]`. -/
def Hd (c dst src : Slice UInt8) (q an : Int64) (s : hcSeq) : Prop :=
  (0 ≤ q.toInt ∧ q.toInt ≤ c.data.size ∧ (c.data.size : Int) = dst.data.size) ∧
    HcGo.Head (bytes c) (bytes src) q.toInt.toNat an.toInt.toNat (conv s.pos - an : Int64).toInt.toNat (conv s.mLen - 4 : Int64).toInt.toNat
/-- What the loop asks for after a turn. -/
abbrev Nx (o dst src : Slice UInt8) (seqs : Slice hcSeq) (q i f : Int64) (s : hcSeq) (mb : Nat) : Prop :=
  (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 × Int64 => (seqs.len.toInt - x.2.2.2.toInt).toNat).EvalsBelow
      (o, q, conv s.pos + conv s.mLen, i + 1) mb ∧
    (0 ≤ (i + 1).toInt ∧ (i + 1).toInt ≤ seqs.len.toInt) ∧ (seqs.data.size : Int) = seqs.len.toInt ∧ ((o.data.size : Int) = dst.data.size ∧ True) ∧
      (∀ k : Int, k = (i + 1).toInt → todo o src seqs q (conv s.pos + conv s.mLen) (Int64.ofInt k) f) ∧ (false = true → ¬ i + 1 < seqs.len)
abbrev Ev (seqs : Slice hcSeq) (d : Slice UInt8) (di an i : Int64) (mb : Nat) : Prop :=
  (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 × Int64 => (seqs.len.toInt - x.2.2.2.toInt).toNat).EvalsTo (d, di, an, i) mb

theorem ctx {d dst src : Slice UInt8} {seqs : Slice hcSeq} {di an i f : Int64} {s : hcSeq} {P E A B W : Prop}
    (pre : ((src.data.size : Int) < 281474976710656 ∧ (dst.data.size : Int) < 281474976710656) ∧ P)
    (g : (0 ≤ i.toInt ∧ i.toInt < seqs.data.size) ∧ s = seqs.data[i.toInt.toNat]!)
    (I : E ∧ A ∧ B ∧ ((d.data.size : Int) = dst.data.size ∧ True) ∧ (∀ k : Int, k = i.toInt → todo d src seqs di an (Int64.ofInt k) f) ∧ W) :
    Cx d dst src seqs di an i f s := by
  obtain ⟨T, p, le, o⟩ := cur I.2.2.2.2.1 g.1 g.2
  have D := T.1.1
  obtain ⟨d0, a0, dl, S⟩ := D
  obtain ⟨L, M, l1, l2, _, l3, _⟩ := lens a0 p le o
  rw [bytes_len] at dl
  exact ⟨pre.1.1, pre.1.2, I.2.2.2.1.1, T, p, le, o, g.1, g.2, d0, a0, dl, S, L, M, l1, l2, l3⟩

variable {d dst src a c r o1 o2 e : Slice UInt8} {seqs : Slice hcSeq} {di an i q l f : Int64} {s : hcSeq} {v w t : UInt8} {mb : Nat}

theorem one (h0 : 0 ≤ q.toInt) (h : q.toInt < 281474976710656) : (q + 1).toInt = q.toInt + 1 := by
  have c1 : (1 : Int64).toInt = 1 := rfl
  rw [add64, c1] <;> rw [c1] <;> omega

theorem Cx.tok (X : Cx d dst src seqs di an i f s) (hv : v = UInt8.ofNat (nib (conv s.mLen - 4 : Int64).toInt.toNat))
    (hw : w = UInt8.ofNat (nib (conv s.pos - an : Int64).toInt.toNat * 16)) (s1 : St a d di v) (g : Gt t a di) (s2 : St c a di (t ||| w)) :
    bytes c = (bytes d).set di.toInt.toNat (b (nib (conv s.pos - an : Int64).toInt.toNat * 16 + nib (conv s.mLen - 4 : Int64).toInt.toNat)) ∧
      (c.data.size : Int) = dst.data.size ∧ di.toInt < d.data.size ∧ (di + 1).toInt = di.toInt + 1 := by
  have h1 := s1.1; have h2 := s1.2.1; have h3 := s2.2.1; have z := X.z; have zd := X.zd
  refine ⟨?_, by omega, by omega, one (by omega) (by omega)⟩
  rw [token s1.2.1 s1.2.2 g.2 s2.2.1 s2.2.2, nibs hv hw]

theorem Cx.few (X : Cx d dst src seqs di an i f s) (lt : (conv s.pos - an : Int64) < 15)
    (hv : v = UInt8.ofNat (nib (conv s.mLen - 4 : Int64).toInt.toNat)) (s1 : St a d di v) (g : Gt t a di)
    (s2 : St c a di (t ||| conv ((conv s.pos - an : Int64) <<< 4))) : Hd c dst src (di + 1) an s := by
  have L := X.L; have l1 := X.l1; have d0 := X.d0; have z := X.z
  obtain ⟨t1, t2, t3, t4⟩ := X.tok hv (high_small (by omega) lt) s1 g s2
  have lt : (conv s.pos - an : Int64).toInt < 15 := lt64.1 lt
  refine ⟨⟨by omega, by omega, t2⟩, ?_⟩
  rw [t4, t1, show (di.toInt + 1).toNat = di.toInt.toNat + 1 by omega]
  exact HcGo.head_small X.S (by rw [bytes_len]; omega) (by omega)

theorem Cx.start (X : Cx d dst src seqs di an i f s) (lt : ¬ (conv s.pos - an : Int64) < 15)
    (hv : v = UInt8.ofNat (nib (conv s.mLen - 4 : Int64).toInt.toNat)) (s1 : St a d di v) (g : Gt t a di) (s2 : St c a di (t ||| 240)) :
    (((c.data.size : Int) = dst.data.size ∧ True) ∧ litRun c src (di + 1) an (conv s.pos - an) (conv s.mLen - 4) (conv s.pos - an - 15)) ∧
      (false = true → ¬ (255 : Int64) ≤ conv s.pos - an - 15) := by
  have L := X.L; have M := X.M; have l1 := X.l1; have l2 := X.l2; have l3 := X.l3; have d0 := X.d0; have z := X.z; have a0 := X.a0; have zs := X.zs
  obtain ⟨t1, t2, t3, t4⟩ := X.tok hv (high_big lt) s1 g s2
  have lt : ¬ (conv s.pos - an : Int64).toInt < 15 := fun h => lt (lt64.2 h)
  refine ⟨⟨⟨t2, trivial⟩, ?_⟩, nofun⟩
  have R := HcGo.lit_start (mLen := (conv s.mLen - 4 : Int64).toInt.toNat) (lLen := (conv s.pos - an : Int64).toInt.toNat) X.S (by rw [bytes_len]; omega) (by omega)
  rw [← t1] at R
  have c15 : (15 : Int64).toInt = 15 := rfl
  have e5 : (conv s.pos - an - 15 : Int64).toInt = (((conv s.pos - an : Int64).toInt.toNat - 15 : Nat) : Int) := by
    rw [sub64, c15] <;> (try rw [c15]) <;> omega
  have e1 : (di + 1).toInt = ((di.toInt.toNat + 1 : Nat) : Int) := by omega
  have e2 : ((an.toInt.toNat : Nat) : Int) = an.toInt := by omega
  have e3 : (((conv s.pos - an : Int64).toInt.toNat : Nat) : Int) = (conv s.pos - an : Int64).toInt := by omega
  have e4 : (((conv s.mLen - 4 : Int64).toInt.toNat : Nat) : Int) = (conv s.mLen - 4 : Int64).toInt := by omega
  rw [← e5, ← e1, e2, e3, e4] at R
  exact R

theorem lstep {L M : Int64} (zd : (dst.data.size : Int) < 281474976710656)
    (E : (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 => x.2.2.toInt.toNat).EvalsTo (e, q, l) mb)
    (z : (e.data.size : Int) = dst.data.size) (R : litRun e src q an L M l) (h : 255 ≤ l) (st : St c e q 255) :
    (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 => x.2.2.toInt.toNat).EvalsBelow (c, q + 1, l - 255) mb ∧
      (((c.data.size : Int) = dst.data.size ∧ True) ∧ litRun c src (q + 1) an L M (l - 255)) ∧ (false = true → ¬ 255 ≤ l - 255) := by
  have h : 255 ≤ l.toInt := le64.1 h
  have ⟨r1, r2⟩ := st.1
  have z' := st.2.1
  have cc : (255 : Int64).toInt = 255 := rfl
  have B := l.toInt_lt
  have e1 : (l - 255).toInt = l.toInt - 255 := by rw [sub64, cc] <;> rw [cc] <;> omega
  have e2 : (q + 1).toInt = q.toInt + 1 := one r1 (by omega)
  refine ⟨measure_down E (by dsimp only; omega), ⟨⟨by omega, trivial⟩, ?_⟩, nofun⟩
  have R := HcGo.lit_step R (by rw [bytes_len]; exact r2) h
  show HcGo.LitRun _ _ _ _ _ _ _
  rw [e1, e2, bytes_set st.2.1 st.2.2]
  exact R

theorem Cx.fin (X : Cx d dst src seqs di an i f s) (z : (e.data.size : Int) = dst.data.size)
    (R : litRun e src q an (conv s.pos - an) (conv s.mLen - 4) l) (h : ¬ (255 : Int64) ≤ l) (st : St c e q (conv l)) : Hd c dst src (q + 1) an s := by
  have h : ¬ 255 ≤ l.toInt := fun x => h (le64.2 x)
  have ⟨r1, r2⟩ := st.1
  have z' := st.2.1; have zd := X.zd
  have l0 : 0 ≤ l.toInt := R.2.2.1
  have e2 : (q + 1).toInt = q.toInt + 1 := one r1 (by omega)
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  have R := HcGo.lit_end R (by rw [bytes_len]; exact r2) (by omega)
  rw [e2, bytes_set st.2.1 st.2.2, byte_small l0 (by omega), show (q.toInt + 1).toNat = q.toInt.toNat + 1 by omega]
  exact R

theorem Cx.args (X : Cx d dst src seqs di an i f s) (H : Hd c dst src q an s) :
    0 ≤ q.toInt ∧ q.toInt ≤ c.data.size ∧ 0 ≤ an.toInt ∧ 0 ≤ (conv s.pos - an : Int64).toInt ∧
      an.toInt + (conv s.pos - an : Int64).toInt ≤ src.data.size ∧ (src.data.size : Int) < 281474976710656 ∧ (c.data.size : Int) < 281474976710656 := by
  have L := X.L; have l1 := X.l1; have l2 := X.l2; have l3 := X.l3; have zd := X.zd
  have ⟨h1, h2, h3⟩ := H.1
  exact ⟨h1, h2, X.a0, by omega, by omega, X.zs, by omega⟩

/-- The bounds of the slices in `copy(dst[di-2-lLen:di-2], src[anchor:anchor+lLen])`, once the byte after the first was written. -/
theorem Cx.cut (X : Cx d dst src seqs di an i f s) (H : Hd c dst src q an s) (b1 : St o1 c (q + (conv s.pos - an + 2) - 2) v) (z : o2.data.size = o1.data.size) :
    (0 ≤ (q + (conv s.pos - an + 2) - 2 - (conv s.pos - an) : Int64).toInt ∧
      (q + (conv s.pos - an + 2) - 2 - (conv s.pos - an) : Int64).toInt ≤ (q + (conv s.pos - an + 2) - 2 : Int64).toInt ∧
      (q + (conv s.pos - an + 2) - 2 : Int64).toInt ≤ o2.data.size) ∧
    an.toInt ≤ (an + (conv s.pos - an) : Int64).toInt ∧ (an + (conv s.pos - an) : Int64).toInt ≤ src.data.size := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := X.args H
  have e : (an + (conv s.pos - an) : Int64).toInt = an.toInt + (conv s.pos - an : Int64).toInt := add64 (by omega) (by omega)
  have ⟨_, e3, _, e5⟩ := places h1 h4 (by omega) (by omega)
  have b := b1.1; have b' := b1.2.1
  exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
/-- What the copy did. -/
theorem Cx.lit {part tail r : Slice UInt8} (X : Cx d dst src seqs di an i f s) (H : Hd c dst src q an s)
    (p : (part.data.size : Int) = (q + (conv s.pos - an + 2) - 2 : Int64).toInt - (q + (conv s.pos - an + 2) - 2 - (conv s.pos - an) : Int64).toInt ∧
      ∀ k : Nat, k < part.data.size → part.data[k]! = o2.data[(q + (conv s.pos - an + 2) - 2 - (conv s.pos - an) : Int64).toInt.toNat + k]!)
    (t : (tail.data.size : Int) = (an + (conv s.pos - an) : Int64).toInt - an.toInt ∧ ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (rv : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (a' : a.data.size = o2.data.size ∧ ∀ k : Nat, a.data[k]! = if (q + (conv s.pos - an + 2) - 2 - (conv s.pos - an) : Int64).toInt.toNat ≤ k ∧
      k < (q + (conv s.pos - an + 2) - 2 : Int64).toInt.toNat then r.data[k - (q + (conv s.pos - an + 2) - 2 - (conv s.pos - an) : Int64).toInt.toNat]! else o2.data[k]!) :
    copied a o2 src q an (conv s.pos - an) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := X.args H
  have ⟨_, e3, _, e5⟩ := places h1 h4 (by omega) (by omega)
  exact copied_of h1 h3 h4 (add64 (by omega) (by omega)) e5 (by omega) p.1 t.1 t.2 p.2 rv a'.2 a'.1
theorem Cx.off (X : Cx d dst src seqs di an i f s) (H : Hd c dst src q an s) (b1 : St o1 c (q + (conv s.pos - an + 2) - 2) (conv s.offset))
    (b2 : St o2 o1 (q + (conv s.pos - an + 2) - 1) (conv (s.offset >>> 8))) (C : copied a o2 src q an (conv s.pos - an)) :
    HcGo.Pre ((bytes a).take (q + (conv s.pos - an + 2)).toInt.toNat) (bytes src) (HcGo.M (triple s)) ∧
      0 ≤ (q + (conv s.pos - an + 2)).toInt ∧ (q + (conv s.pos - an + 2)).toInt ≤ a.data.size ∧ (a.data.size : Int) = dst.data.size := by
  have h := H.1.2.2
  have ⟨p1, p2, p3, p4⟩ := pre_of X.zs (X.args H).2.2.2.2.2.2 X.a0 X.p X.le X.o H.1.1 H.2 b1 b2 C
  exact ⟨p1, p2, p3, by omega⟩

theorem Cx.small (X : Cx d dst src seqs di an i f s) (E : Ev seqs d di an i mb) (h : ¬ (15 : Int64) ≤ conv s.mLen - 4)
    (F : HcGo.Pre ((bytes o2).take q.toInt.toNat) (bytes src) (HcGo.M (triple s)) ∧ 0 ≤ q.toInt ∧ q.toInt ≤ o2.data.size ∧ (o2.data.size : Int) = dst.data.size) :
    Nx o2 dst src seqs q i f s mb := by
  have h : ¬ 15 ≤ (conv s.mLen - 4 : Int64).toInt := fun x => h (le64.2 x)
  have M := X.M
  exact turn X.T X.p X.le X.o X.hi X.e E F.2.2.2 F.2.1 F.2.2.1 (HcGo.match_small F.1 (by show s.mLen.toInt.toNat < 19; omega))

theorem Cx.mstart (X : Cx d dst src seqs di an i f s) (h : (15 : Int64) ≤ conv s.mLen - 4)
    (F : HcGo.Pre ((bytes o2).take q.toInt.toNat) (bytes src) (HcGo.M (triple s)) ∧ 0 ≤ q.toInt ∧ q.toInt ≤ o2.data.size ∧ (o2.data.size : Int) = dst.data.size) :
    (((o2.data.size : Int) = dst.data.size ∧ True) ∧ matchRun o2 src s q (conv s.mLen - 4 - 15)) ∧ (false = true → ¬ (255 : Int64) ≤ conv s.mLen - 4 - 15) := by
  have h : 15 ≤ (conv s.mLen - 4 : Int64).toInt := le64.1 h
  have M := X.M; have zs := X.zs; have l3 := X.l3
  have B := s.mLen.toInt_lt
  have c15 : (15 : Int64).toInt = 15 := rfl
  have e5 : (conv s.mLen - 4 - 15 : Int64).toInt = s.mLen.toInt - 19 := by rw [sub64, c15] <;> (try rw [c15]) <;> omega
  refine ⟨⟨⟨F.2.2.2, trivial⟩, ?_⟩, nofun⟩
  have R := HcGo.match_start (m := triple s) F.1 (by have := F.2.2.1; rw [bytes_len]; omega) (by show 19 ≤ s.mLen.toInt; omega)
  rw [show ((q.toInt.toNat : Nat) : Int) = q.toInt by have := F.2.1; omega] at R
  show HcGo.MatchRun _ _ _ _ _
  rw [e5]
  exact R

theorem mstep (zd : (dst.data.size : Int) < 281474976710656)
    (E : (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 => x.2.2.toInt.toNat).EvalsTo (e, q, l) mb)
    (z : (e.data.size : Int) = dst.data.size) (R : matchRun e src s q l) (h : 255 ≤ l) (st : St c e q 255) :
    (Variant.ofMeasure (Pred := Prop) fun x : Slice UInt8 × Int64 × Int64 => x.2.2.toInt.toNat).EvalsBelow (c, q + 1, l - 255) mb ∧
      (((c.data.size : Int) = dst.data.size ∧ True) ∧ matchRun c src s (q + 1) (l - 255)) ∧ (false = true → ¬ 255 ≤ l - 255) := by
  have h : 255 ≤ l.toInt := le64.1 h
  have ⟨r1, r2⟩ := st.1
  have z' := st.2.1
  have cc : (255 : Int64).toInt = 255 := rfl
  have B := l.toInt_lt
  have e1 : (l - 255).toInt = l.toInt - 255 := by rw [sub64, cc] <;> rw [cc] <;> omega
  have e2 : (q + 1).toInt = q.toInt + 1 := one r1 (by omega)
  refine ⟨measure_down E (by dsimp only; omega), ⟨⟨by omega, trivial⟩, ?_⟩, nofun⟩
  have R := HcGo.match_step R (by rw [bytes_len]; exact r2) h
  show HcGo.MatchRun _ _ _ _ _
  rw [e1, e2, bytes_set st.2.1 st.2.2]
  exact R

theorem Cx.mend (X : Cx d dst src seqs di an i f s) (E : Ev seqs d di an i mb) (z : (e.data.size : Int) = dst.data.size)
    (R : matchRun e src s q l) (h : ¬ (255 : Int64) ≤ l) (st : St c e q (conv l)) : Nx c dst src seqs (q + 1) i f s mb := by
  have h : ¬ 255 ≤ l.toInt := fun x => h (le64.2 x)
  have ⟨r1, r2⟩ := st.1
  have z' := st.2.1; have zd := X.zd
  have l0 : 0 ≤ l.toInt := R.2.1
  have e2 : (q + 1).toInt = q.toInt + 1 := one r1 (by omega)
  have R := HcGo.match_end R (by rw [bytes_len]; exact r2) (by omega)
  refine turn X.T X.p X.le X.o X.hi X.e E (by omega) (by omega) (by omega) ?_
  rw [e2, bytes_set st.2.1 st.2.2, byte_small l0 (by omega), show (q.toInt + 1).toNat = q.toInt.toNat + 1 by omega]
  exact R

/-! ### An index that is out of range: `dst` is too short -/
theorem St.no {P : Prop} (h : St a d q v) (c : ¬ (0 ≤ q.toInt ∧ q.toInt < a.data.size)) : P := absurd h.1 (h.2.1 ▸ c)
theorem Cx.no_token (X : Cx d dst src seqs di an i f s) (c : ¬ (0 ≤ di.toInt ∧ di.toInt < d.data.size)) : short dst src := by
  have := X.d0; have z := X.z
  have h := HcGo.Done.short X.T.1.1 (by rw [bytes_len]; omega)
  rw [bytes_len, bytes_len] at h; show dst.data.size < _; omega
theorem Cx.no_lit (X : Cx d dst src seqs di an i f s) (z : (e.data.size : Int) = dst.data.size) (R : litRun e src q an (conv s.pos - an) (conv s.mLen - 4) l)
    (c : ¬ (0 ≤ q.toInt ∧ q.toInt < e.data.size)) : short dst src := by
  have := R.1; have L := X.L; have := X.l2; have := X.l3
  have h := HcGo.LitRun.short R (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)
  rw [bytes_len, bytes_len] at h; show dst.data.size < _; omega
theorem Cx.no_off (X : Cx d dst src seqs di an i f s) (H : Hd c dst src q an s) (z : r.data.size = c.data.size)
    (h : ¬ (0 ≤ (q + (conv s.pos - an + 2) - 2 : Int64).toInt ∧ (q + (conv s.pos - an + 2) - 2 : Int64).toInt < r.data.size) ∨
      ¬ (0 ≤ (q + (conv s.pos - an + 2) - 1 : Int64).toInt ∧ (q + (conv s.pos - an + 2) - 1 : Int64).toInt < r.data.size)) : short dst src := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := X.args H
  have L := X.L; have l3 := X.l3; have O := X.o.start; have z' := H.1.2.2
  have O : s.pos.toInt.toNat + 12 ≤ (bytes src).length := O
  rw [bytes_len] at O
  have ⟨_, e3, e4, _⟩ := places h1 h4 (by omega) (by omega)
  rw [e3, e4] at h
  have h := HcGo.Head.short H.2 (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)
  rw [bytes_len, bytes_len] at h; show dst.data.size < _; omega
theorem Cx.no_match (_X : Cx d dst src seqs di an i f s) (z : (e.data.size : Int) = dst.data.size) (R : matchRun e src s q l)
    (c : ¬ (0 ≤ q.toInt ∧ q.toInt < e.data.size)) : short dst src := by
  have := R.1
  have h := HcGo.MatchRun.short R (by rw [bytes_len]; omega)
  rw [bytes_len, bytes_len] at h; show dst.data.size < _; omega
theorem Cx.lo {d dst src : Slice UInt8} {seqs : Slice hcSeq} {di an i f : Int64} {s : hcSeq} (X : Cx d dst src seqs di an i f s)
    (h : (conv s.mLen - 4 : Int64) < 15) : (conv (conv s.mLen - 4 : Int64) : UInt8) = UInt8.ofNat (Fmt.nib (conv s.mLen - 4 : Int64).toInt.toNat) :=
  low_small (by have := X.M; have := X.l2; omega) h
theorem no15 {x : Int64} (h : x < 15) (h' : 15 ≤ x) : False := by
  have := lt64.1 h; have := le64.1 h'; have c : (15 : Int64).toInt = 15 := rfl; omega
theorem is15 {x : Int64} (h : ¬ x < 15) : 15 ≤ x := by
  have := mt lt64.2 h; have c : (15 : Int64).toInt = 15 := rfl; exact le64.2 (by omega)

theorem all_done {d src : Slice UInt8} {seqs : Slice hcSeq} {di an i f : Int64} (T : todo d src seqs di an (Int64.ofInt i.toInt) f) (h : i.toInt ≤ seqs.len.toInt) (h' : ¬ i < seqs.len) :
    ends seqs f an := by
  have n1 : seqs.len.toInt = seqs.data.size := Slice.toInt_len seqs
  have n2 : ¬ i.toInt < seqs.len.toInt := mt lt64.2 h'
  have T := T.2
  rw [Int64.ofInt_toInt] at T
  have L : (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).length ≤ i.toInt.toNat := by
    rw [List.length_map, Array.length_toList]; omega
  rw [List.take_of_length_le L] at T
  exact T
theorem encodeHC.correct : encodeHC.spec := by
  intro dst src di anchor seqs
  have get_dst := fun (a : Slice UInt8) i => get_may a i (short dst src)
  have set_dst := fun (a : Slice UInt8) i v => set_may a i v (short dst src)
  have get_seq := fun i => get_may seqs i (short dst src)
  vcgen [encodeHC, -Slice.get_spec, -Slice.set_spec, get_dst, set_dst, get_seq]
  all_goals clear get_dst set_dst get_seq
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_prop_eq_and] at *)
  all_goals (try simp only [same] at *)
  all_goals (try have X := ctx ⟪(_ ∧ _) ∧ todo _ _ _ _ _ _ _⟫ ⟨⟪0 ≤ Int64.toInt _ ∧ _ < ((Slice.data (α := hcSeq) _).size : Int)⟫, rfl⟩ ⟪Ev _ _ _ _ _ _ ∧ _⟫)
  all_goals (try (exfalso; exact no15 ⟪conv (hcSeq.mLen _) - 4 < (15 : Int64)⟫ ⟪(15 : Int64) ≤ conv (hcSeq.mLen _) - 4⟫))
  all_goals (try (exfalso; exact ⟪¬ (15 : Int64) ≤ conv (hcSeq.mLen _) - 4⟫ (is15 ⟪¬ conv (hcSeq.mLen _) - 4 < (15 : Int64)⟫)))
  all_goals (try first
    | have J := ⟪((_ ∧ True) ∧ litRun _ _ _ _ _ _ _) ∧ (True → _)⟫; have H := X.fin J.1.1.1 J.1.2 (J.2 trivial) ⟪_⟫
    | have H := X.few ⟪_⟫ (X.lo ⟪_⟫) ⟪_⟫ ⟨⟪_⟫, rfl⟩ ⟪_⟫
    | have H := X.few ⟪_⟫ (low_big ⟪_⟫) ⟪_⟫ ⟨⟪_⟫, rfl⟩ ⟪_⟫)
  all_goals (try have A := X.args H)
  all_goals (try have B1 := ⟪St _ _ (_ + (_ + 2) - 2) _⟫)
  all_goals (try have B2 := ⟪St _ _ (_ + (_ + 2) - 1) _⟫)
  all_goals (try have U := X.cut H B1 B2.2.1)
  all_goals (try have C := X.lit H ⟪_⟫ ⟪_⟫ (⟪_ ∧ _ ∧ ∀ _ : Nat, _ → _⟫).2.2 ⟪_⟫)
  all_goals (try have F := X.off H B1 B2 C)
  all_goals (try first
    | have K := ⟪((_ ∧ True) ∧ matchRun _ _ _ _ _) ∧ (True → _)⟫; have G := X.mend ⟪Ev _ _ _ _ _ _ ∧ _⟫.1 K.1.1.1 K.1.2 (K.2 trivial) ⟪_⟫
    | have K := ⟪_ ∧ ((_ ∧ True) ∧ matchRun _ _ _ _ _) ∧ _⟫; have G := mstep X.zd K.1 K.2.1.1.1 K.2.1.2 ⟪_⟫ ⟪_⟫
    | have K := ⟪_ ∧ ((_ ∧ True) ∧ matchRun _ _ _ _ _) ∧ _⟫
    | have G := X.small ⟪Ev _ _ _ _ _ _ ∧ _⟫.1 ⟪_⟫ F
    | have G := X.mstart ⟪_⟫ F
    | have K := ⟪_ ∧ ((_ ∧ True) ∧ litRun _ _ _ _ _ _ _) ∧ _⟫; have G := lstep X.zd K.1 K.2.1.1.1 K.2.1.2 ⟪_⟫ ⟪_⟫
    | have K := ⟪_ ∧ ((_ ∧ True) ∧ litRun _ _ _ _ _ _ _) ∧ _⟫
    | have G := X.start ⟪_⟫ (X.lo ⟪_⟫) ⟪_⟫ ⟨⟪_⟫, rfl⟩ ⟪_⟫
    | have G := X.start ⟪_⟫ (low_big ⟪_⟫) ⟪_⟫ ⟨⟪_⟫, rfl⟩ ⟪_⟫)
  all_goals (try with_reducible first
    | exact G.1 | exact G.1.1 | exact G.1.1.1 | exact G.1.2 | exact G.2.1 | exact G.2.1.1 | exact G.2.1.1.1 | exact G.2.1.2 | exact G.2.2.1 | exact G.2.2.2.1.1 | exact G.2.2.2.2.1 _ ⟪_⟫
    | exact U.1.1 | exact U.1.2.1 | exact U.1.2.2 | exact U.2.1 | exact U.2.2
    | (have R := ⟪(_ = _) ∧ Int64.toInt _ = ((min _ _ : Nat) : Int) ∧ _⟫; have P := ⟪((Slice.data (α := UInt8) _).size : Int) = Int64.toInt (_ - 2) - _ ∧ _⟫; rw [R.1]; exact P.1)
    | exact A.1 | exact A.2.1 | exact A.2.2.1 | exact A.2.2.2.1 | exact A.2.2.2.2.1 | exact A.2.2.2.2.2.1 | exact A.2.2.2.2.2.2
    | exact K.2.1.1.1 | exact K.2.1.2 | assumption)
  -- An index that is out of range.
  all_goals (try have c := ⟪¬ (0 ≤ Int64.toInt _ ∧ _)⟫)
  all_goals (try with_reducible first
    | exact St.no ⟪St _ _ _ _⟫ c
    | exact X.no_token c
    | (have K := ⟪_ ∧ ((_ ∧ True) ∧ litRun _ _ _ _ _ _ _) ∧ _⟫; exact X.no_lit K.2.1.1.1 K.2.1.2 c)
    | (have K := ⟪((_ ∧ True) ∧ litRun _ _ _ _ _ _ _) ∧ (True → _)⟫; exact X.no_lit K.1.1.1 K.1.2 c)
    | (have K := ⟪_ ∧ ((_ ∧ True) ∧ matchRun _ _ _ _ _) ∧ _⟫; exact X.no_match K.2.1.1.1 K.2.1.2 c)
    | (have K := ⟪((_ ∧ True) ∧ matchRun _ _ _ _ _) ∧ (True → _)⟫; exact X.no_match K.1.1.1 K.1.2 c)
    | exact X.no_off H rfl (.inl c)
    | exact X.no_off H B1.2.1 (.inr c)
    | (have I := ⟪Ev _ _ _ _ _ _ ∧ _⟫; have I1 := I.2.1.1; have I2 := I.2.2.1; have I3 := lt64.1 ⟪(_ : Int64) < _⟫; exfalso; omega))
  -- What is left is before the loop, and after it.
  all_goals have N : seqs.len.toInt = seqs.data.size := Slice.toInt_len seqs
  all_goals first
    | (have I := ⟪Ev _ _ _ _ _ _ ∧ _⟫; with_reducible first | exact I.2.1.1 | exact I.2.1.2 | exact I.2.2.1 | exact I.2.2.2.1.1 | exact I.2.2.2.2.1 _ ⟪_⟫)
    | (have I := ⟪(0 ≤ Int64.toInt _ ∧ _) ∧ _ ∧ (_ ∧ True) ∧ _⟫
       have T := I.2.2.2.1 _ rfl
       first | exact I.2.2.1.1 | exact T.1.1 | exact all_done T I.1.2 (I.2.2.2.2 trivial))
    | exact N.symm | decide | (show (0 : Int) ≤ Int64.toInt seqs.len; omega)
    | (subst_vars; exact (⟪(_ ∧ _) ∧ todo _ _ _ _ _ 0 _⟫).2)
go_spec encodeHC.correct
end internal.lz4block
