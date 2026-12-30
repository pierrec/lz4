import Lz4.Go.Common
/-! # `decodeBlockGo`, which decodes a block where there is no assembly: the steps of its loops -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len getD_at)
namespace internal.lz4block.DecSteps
set_option maxHeartbeats 1600000

/-! ### Unsigned integers -/
theorem conv_int (x : UInt64) : ((conv x : Int64).toInt = x.toNat ∧ x.toNat < 9223372036854775808) ∨ ((conv x : Int64).toInt < 0 ∧ 9223372036854775808 ≤ x.toNat) := by
  rw [conv_uint64_int64]
  have := x.toNat_lt
  by_cases h : x.toNat < 9223372036854775808
  · exact .inl ⟨Int.bmod_eq_of_le (by omega) (by omega), h⟩
  · refine .inr ⟨?_, by omega⟩
    rw [Int.bmod_def]; split <;> omega
theorem small {x : UInt64} {n : Nat} (h : x.toNat ≤ n) (z : n < 9223372036854775808) : (conv x : Int64).toInt = x.toNat := by
  rcases conv_int x with h | h <;> omega
theorem len_u (s : Slice UInt8) : (conv s.len : UInt64).toNat = s.data.size := by
  rw [conv_int64_uint64, len64]; have := s.size_lt; omega
theorem conv_byte (x : UInt8) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt
  show (UInt64.ofInt (x.toNat : Int)).toNat = _
  rw [UInt64.ofInt, UInt64.toNat_ofNat']; omega
theorem w0 : (0 : UInt64).toNat = 0 := rfl
theorem w1 : (1 : UInt64).toNat = 1 := rfl
theorem w2 : (2 : UInt64).toNat = 2 := rfl
theorem w4 : (4 : UInt64).toNat = 4 := rfl
theorem w15 : (15 : UInt64).toNat = 15 := rfl
theorem w16 : (16 : UInt64).toNat = 16 := rfl
theorem w19 : (19 : UInt64).toNat = 19 := rfl
theorem w255 : (255 : UInt64).toNat = 255 := rfl
theorem eq_u {a b : UInt64} : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
theorem add_u {a b : UInt64} (h : a.toNat + b.toNat < 18446744073709551616) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
theorem sub_u {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  have := a.toNat_lt; rw [UInt64.toNat_sub]; omega
theorem high (b : UInt64) : (b >>> 4).toNat = b.toNat / 16 := by
  rw [UInt64.toNat_shiftRight, w4, Nat.shiftRight_eq_div_pow]
theorem low (b : UInt64) : (b &&& 15).toNat = b.toNat % 16 := by
  rw [UInt64.toNat_and, w15]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4

theorem get_bytes (s : Slice UInt8) (k : Nat) : (bytes s).getD k 0 = (s.data[k]!).toBitVec := by
  rw [List.getD_eq_getElem?_getD, getD_at]
  split
  · rfl
  · next h => rw [getElem!_neg s.data k h]; rfl
theorem get_nat (s : Slice UInt8) (k : Nat) : ((bytes s).getD k 0).toNat = (s.data[k]!).toNat := by rw [get_bytes]; rfl

variable {dst src dict d d' part from_ t E P : Slice UInt8} {si di b l m off n w lo : UInt64} {i : Int64}

/-! ### When it returns -/
/-- `src` is not a block that fits in `dst`. -/
def Bad (dst src dict : Slice UInt8) : Prop := Lz4.Block.decode (bytes dict) dst.data.size (bytes src) = none
theorem bad_of (z : (d.data.size : Int) = dst.data.size) (h : Lz4.Block.decode (bytes dict) (bytes d).length (bytes src) = none) : Bad dst src dict := by
  rw [bytes_len, show d.data.size = dst.data.size by omega] at h; exact h
theorem bad_ok {r : Int64} (h : Bad dst src dict) (z : d.data.size = dst.data.size) (e : r.toInt = -2) : decoded dst src dict d src dict r := by
  refine ⟨rfl, rfl, by rw [bytes_len, bytes_len, z], ?_⟩
  unfold Bad at h; rw [bytes_len, h]; dsimp only; omega
theorem bad_empty (h : src.len = 0) : Bad dst src dict := by
  have := len64 src; rw [h] at this
  have : src.data.size = 0 := by simpa using this.symm
  have : bytes src = [] := List.eq_nil_of_length_eq_zero (by rw [bytes_len, this])
  rw [Bad, this]; rfl
theorem done_ok {r : Int64} (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (A : beforeSeq d src dict si di) (h : beyond src si ≤ 0) (e : r.toInt = (conv di : Int64).toInt) : decoded dst src dict d src dict r := by
  have h : (src.data.size : Int) - si.toNat ≤ 0 := h
  have D := DecGo.At.done A (by rw [bytes_len]; omega)
  have l : di.toNat ≤ d.data.size := by have := A.2.1; rwa [bytes_len] at this
  have c := small (n := d.data.size) l (by omega)
  refine ⟨rfl, rfl, by rw [bytes_len, bytes_len]; omega, ?_⟩
  rw [bytes_len] at D ⊢
  rw [show dst.data.size = d.data.size by omega, D]
  have q : ((bytes d).take di.toNat).length = di.toNat := by rw [List.length_take, bytes_len]; omega
  exact ⟨by rw [q, e, c], by rw [q]; exact l, by rw [q]⟩

/-! ### The token and the number of literals -/
theorem seq_first (h : ¬ src.len = 0) : beforeSeq dst src dict 0 0 := DecGo.start fun e => h (Int64.toInt_inj.1 (by
  have := congrArg List.length e; rw [bytes_len] at this; rw [len64, this]; rfl))
theorem seq_in (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : si < conv src.len) :
    0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt < src.data.size ∧ (conv si : Int64).toInt.toNat = si.toNat := by
  have h := UInt64.lt_iff_toNat_lt.1 h; rw [len_u] at h
  have := small (n := src.data.size) (Nat.le_of_lt h) (by omega); omega
theorem token (A : beforeSeq d src dict si di) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : si < conv src.len)
    (e : b = conv (src.data[(conv si : Int64).toInt.toNat]!)) :
    (b >>> 4 = 15 → inLits d src dict (si + 1) di b (b >>> 4)) ∧ (¬ b >>> 4 = 15 → beforeLits d src dict (si + 1) di b (b >>> 4)) := by
  have g := seq_in sp h
  have T := DecGo.At.token A (by rw [bytes_len]; omega)
  have eb : b.toNat = ((bytes src).getD si.toNat 0).toNat := by rw [e, conv_byte, g.2.2, get_nat]
  have := ((bytes src).getD si.toNat 0).isLt
  have e1 : (si + 1).toNat = si.toNat + 1 := by rw [add_u] <;> rw [w1]; omega
  rw [← eb] at T this
  constructor
  · intro q
    have q := eq_u.1 q; rw [high, w15] at q
    show DecGo.InLit _ _ _ _ _ _ _
    rw [e1, high, q]; exact T.1 (by omega)
  · intro q
    have q := mt eq_u.2 q; rw [high, w15] at q
    show DecGo.Lit _ _ _ _ _ _ _
    rw [e1, high]; exact T.2 (by omega)

/-- A length is so small that nothing here is out of range. -/
theorem byte_at (h : 0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt < src.data.size) : (conv si : Int64).toInt.toNat = si.toNat ∧ si.toNat < src.data.size := by
  rcases conv_int si with c | c <;> omega
theorem lits_bad (L : inLits d src dict si di b l) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : ¬ (0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt < src.data.size)) : Bad dst src dict := by
  have g := L.1; rw [bytes_len] at g
  have := small g (by omega)
  exact bad_of z (DecGo.InLit.short L (by rw [bytes_len]; omega))
theorem more_u (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (g : si.toNat < src.data.size) (u : l.toNat ≤ 19 + 255 * si.toNat) (x : UInt8) :
    (l + conv x).toNat = l.toNat + x.toNat ∧ (si + 1).toNat = si.toNat + 1 ∧ ¬ (conv (l + conv x) : Int64) < 0 ∧ (beyond src (si + 1)).toNat < (beyond src si).toNat := by
  have := x.toNat_lt
  have a : (l + conv x).toNat = l.toNat + x.toNat := by rw [add_u] <;> rw [conv_byte]; omega
  have e1 : (si + 1).toNat = si.toNat + 1 := by rw [add_u] <;> rw [w1]; omega
  refine ⟨a, e1, fun h => ?_, ?_⟩
  · have h := lt64.1 h; rw [zero64] at h
    rcases conv_int (l + conv x) with c | c <;> omega
  · show ((src.data.size : Int) - (si + 1).toNat).toNat < ((src.data.size : Int) - si.toNat).toNat
    omega
theorem is255 {x : UInt8} : (conv x : UInt64) = 255 ↔ x.toNat = 255 := by rw [eq_u, conv_byte, w255]
theorem lits_next (L : inLits d src dict si di b l) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : 0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt < src.data.size) :
    ¬ (conv (l + conv (src.data[(conv si : Int64).toInt.toNat]!)) : Int64) < 0 ∧ (beyond src (si + 1)).toNat < (beyond src si).toNat ∧
    ((conv (src.data[(conv si : Int64).toInt.toNat]!) : UInt64) = 255 → inLits d src dict (si + 1) di b (l + conv (src.data[(conv si : Int64).toInt.toNat]!))) ∧
    (¬ (conv (src.data[(conv si : Int64).toInt.toNat]!) : UInt64) = 255 → beforeLits d src dict (si + 1) di b (l + conv (src.data[(conv si : Int64).toInt.toNat]!)) ∧ (0 : Int) < (l + conv (src.data[(conv si : Int64).toInt.toNat]!)).toNat) := by
  obtain ⟨g, g'⟩ := byte_at h
  rw [g]
  have ⟨a, e1, c, f⟩ := more_u (l := l) sp g' (by have := L.2.2.2.2.1; omega) (src.data[si.toNat]!)
  refine ⟨c, f, fun q => ?_, fun q => ?_⟩
  · show DecGo.InLit _ _ _ _ _ _ _
    rw [a, e1, is255.1 q]
    exact DecGo.InLit.more L (by rw [bytes_len]; exact g') (by rw [get_nat]; exact is255.1 q)
  · have := L.2.2.2.1
    refine ⟨?_, by omega⟩
    show DecGo.Lit _ _ _ _ _ _ _
    rw [a, e1, ← get_nat]
    exact DecGo.InLit.last L (by rw [bytes_len]; exact g') (by rw [get_nat]; exact mt is255.2 q)

/-! ### Copies -/
/-- `r` is `s[lo:hi]`. -/
@[reducible] def Part (r s : Slice UInt8) (lo hi : Int64) : Prop := (r.data.size : Int) = hi.toInt - lo.toInt ∧ ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[lo.toInt.toNat + k]!
/-- `t` is `part` after `copy(part, from_)`, which returns `i`. -/
@[reducible] def Copy (t part from_ : Slice UInt8) (i : Int64) : Prop := t.data.size = part.data.size ∧ i.toInt = ((min part.data.size from_.data.size : Nat) : Int) ∧
  ∀ k : Nat, k < part.data.size → t.data[k]! = if k < from_.data.size then from_.data[k]! else part.data[k]!
/-- `d'` is `d` with `t` for `d[lo:hi]`. -/
@[reducible] def Put (d' d t : Slice UInt8) (lo hi : Int64) : Prop := d'.data.size = d.data.size ∧ ∀ k : Nat, d'.data[k]! = if lo.toInt.toNat ≤ k ∧ k < hi.toInt.toNat then t.data[k - lo.toInt.toNat]! else d.data[k]!
/-- After `copy(d[lo:hi], s[a:e])`. -/
theorem copy_at {s : Slice UInt8} {lo hi a e : Int64} (l0 : 0 ≤ lo.toInt) (l1 : lo.toInt ≤ hi.toInt) (p : Part part d lo hi) (f : Part from_ s a e) (c : Copy t part from_ i) (u : Put d' d t lo hi) :
    d'.data.size = d.data.size ∧ i.toInt = min (hi.toInt - lo.toInt) (e.toInt - a.toInt) ∧ (∀ k : Nat, k < lo.toInt.toNat → d'.data[k]! = d.data[k]!) ∧
    ∀ k : Nat, (k : Int) < hi.toInt - lo.toInt → (k : Int) < e.toInt - a.toInt → d'.data[lo.toInt.toNat + k]! = s.data[a.toInt.toNat + k]! := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨f1, f2⟩ := f; obtain ⟨c1, c2, c3⟩ := c; obtain ⟨u1, u2⟩ := u
  refine ⟨u1, by omega, fun k h => by rw [u2, ite_eq_right (by omega)], fun k h h' => ?_⟩
  rw [u2, ite_eq_left (by omega), Nat.add_sub_cancel_left, c3 _ (by omega), ite_eq_left (by omega), f2 _ (by omega)]

/-! ### The literals -/
/-- After the literals. -/
def mid (d src dict : Slice UInt8) (si di b : UInt64) : Prop := DecGo.Mid (bytes dict) (bytes src) (bytes d) si.toNat di.toNat (b.toNat % 16)
theorem lits_none (L : beforeLits d src dict si di b l) (h : ¬ 0 < l) : mid d src dict si di b := by
  have h := mt UInt64.lt_iff_toNat_lt.2 h; rw [w0] at h
  have L : DecGo.Lit _ _ _ _ _ _ _ := L
  rw [show l.toNat = 0 by omega] at L; exact L.zero
/-- `w` is how many bytes it copies, which can be more than `l`. -/
theorem lits_room (L : beforeLits d src dict si di b l) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (l0 : 0 < l) (h : l ≤ 16 ∧ si + 16 < conv src.len ∧ w = 16 ∨ w = l) :
    (¬ (conv (di + w) : Int64).toInt ≤ d.data.size → Bad dst src dict) ∧ (¬ (conv (si + w) : Int64).toInt ≤ src.data.size → Bad dst src dict) ∧
    0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + w) : Int64).toInt ∧ 0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt ≤ (conv (si + w) : Int64).toInt ∧
    (conv di : Int64).toInt = di.toNat ∧ (conv si : Int64).toInt = si.toNat ∧ (conv (di + w) : Int64).toInt = di.toNat + w.toNat ∧ (conv (si + w) : Int64).toInt = si.toNat + w.toNat ∧
    l.toNat ≤ w.toNat ∧ (si + l).toNat = si.toNat + l.toNat ∧ (di + l).toNat = di.toNat + l.toNat := by
  have g1 := L.1; have g2 := L.2.1; have g3 := L.2.2.2.1; rw [bytes_len] at g1 g2
  have l0 := UInt64.lt_iff_toNat_lt.1 l0; rw [w0] at l0
  have a1 := add_u (a := si) (b := l) (by omega); have a2 := add_u (a := di) (b := l) (by omega)
  have ww : w.toNat ≤ 15 + 255 * si.toNat + 16 ∧ l.toNat ≤ w.toNat := by
    rcases h with ⟨h, _, rfl⟩ | rfl
    · have h := UInt64.le_iff_toNat_le.1 h; rw [w16] at *; omega
    · omega
  have b1 := add_u (a := si) (b := w) (by omega); have b2 := add_u (a := di) (b := w) (by omega)
  have c1 := small (x := si) (Nat.le_refl _) (by omega); have c2 := small (x := di) (Nat.le_refl _) (by omega)
  have c3 := small (x := si + w) (Nat.le_refl _) (by omega); have c4 := small (x := di + w) (Nat.le_refl _) (by omega)
  refine ⟨fun q => bad_of z ?_, fun q => bad_of z ?_, by omega, by omega, by omega, by omega, c2, c1, by omega, by omega, ww.2, a1, a2⟩
  · rcases h with ⟨h, h', rfl⟩ | rfl
    · have h := UInt64.le_iff_toNat_le.1 h; have h' := UInt64.lt_iff_toNat_lt.1 h'; rw [len_u, b1] at h'; rw [w16] at *
      exact DecGo.Lit.room L (by omega) h (by rw [bytes_len]; exact h') (by rw [bytes_len]; omega)
    · exact DecGo.Lit.short L (.inl (by rw [bytes_len]; omega))
  · rcases h with ⟨h, h', rfl⟩ | rfl
    · have h' := UInt64.lt_iff_toNat_lt.1 h'; rw [len_u] at h'; omega
    · exact DecGo.Lit.short L (.inr (by rw [bytes_len]; omega))
theorem lits_put (L : beforeLits d src dict si di b l) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (l0 : 0 < l) (h : l ≤ 16 ∧ si + 16 < conv src.len ∧ w = 16 ∨ w = l) (h1 : (conv (di + w) : Int64).toInt ≤ d.data.size) (h2 : (conv (si + w) : Int64).toInt ≤ src.data.size)
    (p : Part part d (conv di) (conv (di + w))) (f : Part from_ src (conv si) (conv (si + w))) (c : Copy t part from_ i) (u : Put d' d t (conv di) (conv (di + w))) :
    (d'.data.size : Int) = dst.data.size ∧ mid d' src dict (si + l) (di + l) b ∧ si.toNat ≤ (si + l).toNat := by
  obtain ⟨_, _, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := lits_room L z sp l0 h
  obtain ⟨q1, _, q3, q4⟩ := copy_at k1 k2 p f c u
  refine ⟨by omega, ?_, by omega⟩
  show DecGo.Mid _ _ _ _ _ _
  rw [k10, k11]
  refine DecGo.Lit.copied L (by rw [bytes_len]; omega) (by rw [bytes_len]; omega) (by rw [bytes_len, bytes_len, q1]) (fun j hj => ?_) fun j hj => ?_
  · rw [get_bytes, get_bytes, q3 j (by omega)]
  · have := q4 j (by omega) (by omega)
    rw [k5, k6, Int.toNat_natCast, Int.toNat_natCast] at this
    rw [get_bytes, get_bytes, this]

/-! ### The offset and the length of the match -/
theorem mid_end (M : mid d src dict si di b) (h : (conv src.len : UInt64) ≤ si) : beforeSeq d src dict si di ∧ beyond src si ≤ 0 := by
  have h := UInt64.le_iff_toNat_le.1 h; rw [len_u] at h
  refine ⟨DecGo.Mid.done M (by rw [bytes_len]; exact h), ?_⟩
  show (src.data.size : Int) - si.toNat ≤ 0; omega
theorem mid_in (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : ¬ (conv src.len : UInt64) ≤ si) :
    (0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt ≤ src.len.toInt ∧ src.len.toInt ≤ src.data.size) ∧ (conv si : Int64).toInt = si.toNat ∧ si.toNat < src.data.size := by
  have h := mt UInt64.le_iff_toNat_le.2 h; rw [len_u] at h
  have := small (x := si) (n := src.data.size) (by omega) (by omega)
  rw [len64]; omega
theorem mid_bad (M : mid d src dict si di b) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : ¬ (conv src.len : UInt64) ≤ si)
    (p : Part part src (conv si) src.len) (q : (part.data.size : Int) < 2) : Bad dst src dict := by
  have k := mid_in sp h; have := p.1; rw [len64] at this
  exact bad_of z (DecGo.Mid.short M (by rw [bytes_len]; exact k.2.2) (by rw [bytes_len]; omega))
theorem mid_off (M : mid d src dict si di b) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : ¬ (conv src.len : UInt64) ≤ si)
    (p : Part part src (conv si) src.len) (q : (2 : Int) ≤ part.data.size ∧ isWord part off) :
    (off = 0 → Bad dst src dict) ∧ (¬ off = 0 → ¬ (19 : UInt64) ≤ (b &&& 15) + 4 → beforeMatch d src dict (si + 2) di off ((b &&& 15) + 4)) ∧
    (¬ off = 0 → (19 : UInt64) ≤ (b &&& 15) + 4 → inLen d src dict (si + 2) di off ((b &&& 15) + 4)) ∧ si.toNat ≤ (si + 2).toNat := by
  have k := mid_in sp h; have ps := p.1; rw [len64] at ps
  obtain ⟨q1, q2⟩ := q
  have q2 : off.toNat = part.data[0]!.toNat + 256 * part.data[1]!.toNat := q2
  rw [p.2 0 (by omega), p.2 1 (by omega), k.2.1, Int.toNat_natCast, Nat.add_zero, ← get_nat, ← get_nat] at q2
  have O := DecGo.Mid.offset M (by rw [bytes_len]; omega) q2
  have e2 : (si + 2).toNat = si.toNat + 2 := by rw [add_u] <;> rw [w2]; omega
  have em : ((b &&& 15) + 4).toNat = b.toNat % 16 + 4 := by rw [add_u] <;> rw [low, w4]; omega
  have oz : off = 0 ↔ off.toNat = 0 := by rw [eq_u, w0]
  have mz : (19 : UInt64) ≤ (b &&& 15) + 4 ↔ b.toNat % 16 = 15 := by rw [UInt64.le_iff_toNat_le, em, w19]; omega
  refine ⟨fun e => bad_of z (O.1 (oz.1 e)), fun e m => ?_, fun e m => ?_, by omega⟩
  · show DecGo.Len _ _ _ _ _ _ _
    rw [e2, em]; exact O.2.1 (mt oz.2 e) (by have := mt mz.2 m; omega)
  · show DecGo.InLen _ _ _ _ _ _ _
    rw [e2, em, mz.1 m]; exact O.2.2 (mt oz.2 e) (mz.1 m)
theorem len_bad (L : inLen d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : ¬ (0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt < src.data.size)) : Bad dst src dict := by
  have g := L.1; rw [bytes_len] at g
  have := small g (by omega)
  exact bad_of z (DecGo.InLen.short L (by rw [bytes_len]; omega))
theorem len_next (L : inLen d src dict si di off m) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : 0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt < src.data.size) :
    ¬ (conv (m + conv (src.data[(conv si : Int64).toInt.toNat]!)) : Int64) < 0 ∧ (beyond src (si + 1)).toNat < (beyond src si).toNat ∧
    ((conv (src.data[(conv si : Int64).toInt.toNat]!) : UInt64) = 255 → inLen d src dict (si + 1) di off (m + conv (src.data[(conv si : Int64).toInt.toNat]!))) ∧
    (¬ (conv (src.data[(conv si : Int64).toInt.toNat]!) : UInt64) = 255 → beforeMatch d src dict (si + 1) di off (m + conv (src.data[(conv si : Int64).toInt.toNat]!))) := by
  obtain ⟨g, g'⟩ := byte_at h
  rw [g]
  have ⟨a, e1, c, f⟩ := more_u (l := m) sp g' L.2.2.2.2.2.1 (src.data[si.toNat]!)
  refine ⟨c, f, fun q => ?_, fun q => ?_⟩
  · show DecGo.InLen _ _ _ _ _ _ _
    rw [a, e1, is255.1 q]
    exact DecGo.InLen.more L (by rw [bytes_len]; exact g') (by rw [get_nat]; exact is255.1 q)
  · show DecGo.Len _ _ _ _ _ _ _
    rw [a, e1, ← get_nat]
    exact DecGo.InLen.last L (by rw [bytes_len]; exact g') (by rw [get_nat]; exact mt is255.2 q)

/-! ### The match -/
/-- What `omega` needs to know of a match. -/
theorem len_nat (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) :
    si.toNat ≤ src.data.size ∧ di.toNat ≤ d.data.size ∧ 1 ≤ off.toNat ∧ off.toNat ≤ 65535 ∧ 4 ≤ m.toNat ∧ m.toNat ≤ 19 + 255 * si.toNat ∧ (di + m).toNat = di.toNat + m.toNat ∧
    (conv (di + m) : Int64).toInt = di.toNat + m.toNat ∧ (conv di : Int64).toInt = di.toNat := by
  obtain ⟨g1, g2, g3, g4, g5, g6, _⟩ := L
  rw [bytes_len] at g1 g2
  have a := add_u (a := di) (b := m) (by omega)
  have c := small (x := di + m) (Nat.le_refl _) (by omega); have c' := small (x := di) (Nat.le_refl _) (by omega)
  exact ⟨g1, g2, g3, g4, g5, g6, a, by omega, c'⟩
/-- The shortcut, which always copies 16 bytes. -/
theorem near_in (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : ((m ≤ off ∧ off < di) ∧ di + 16 ≤ conv d.len)) :
    (conv di : Int64).toInt = di.toNat ∧ (conv (di + 16) : Int64).toInt = di.toNat + 16 ∧ (conv (di - off) : Int64).toInt = di.toNat - off.toNat ∧ (conv (di - off + 16) : Int64).toInt = di.toNat - off.toNat + 16 ∧
    di.toNat + 16 ≤ d.data.size ∧ m.toNat ≤ off.toNat ∧ off.toNat < di.toNat := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := len_nat L z sp
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := UInt64.le_iff_toNat_le.1 h1; have h2 := UInt64.lt_iff_toNat_lt.1 h2; have h3 := UInt64.le_iff_toNat_le.1 h3
  have a := add_u (a := di) (b := 16) (by rw [w16]; omega); have s := sub_u (a := di) (b := off) (by omega)
  have a' := add_u (a := di - off) (b := 16) (by rw [w16]; omega)
  rw [w16] at a a'; rw [len_u] at h3
  have c1 := small (x := di + 16) (Nat.le_refl _) (by omega); have c2 := small (x := di - off) (Nat.le_refl _) (by omega); have c3 := small (x := di - off + 16) (Nat.le_refl _) (by omega)
  omega
theorem near_put (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : ((m ≤ off ∧ off < di) ∧ di + 16 ≤ conv d.len)) (h16 : m ≤ 16)
    (p : Part part d (conv di) (conv (di + 16))) (f : Part from_ d (conv (di - off)) (conv (di - off + 16))) (c : Copy t part from_ i) (u : Put d' d t (conv di) (conv (di + 16))) :
    (d'.data.size : Int) = dst.data.size ∧ beforeSeq d' src dict si (di + m) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := len_nat L z sp
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := near_in L z sp h
  have h16 := UInt64.le_iff_toNat_le.1 h16; rw [w16] at h16
  obtain ⟨q1, _, q3, q4⟩ := copy_at (by omega) (by omega) p f c u
  refine ⟨by omega, ?_⟩
  show DecGo.At _ _ _ _ _
  rw [g7]
  refine DecGo.Len.near L (by omega) k6 (by rw [bytes_len]; omega) (by rw [bytes_len, bytes_len, q1]) (fun j hj => ?_) fun j hj => ?_
  · rw [get_bytes, get_bytes, q3 j (by omega)]
  · have := q4 j (by omega) (by omega)
    rw [k1, k3, Int.toNat_natCast, show ((di.toNat : Int) - off.toNat).toNat = di.toNat - off.toNat by omega] at this
    rw [get_bytes, get_bytes, this]

/-- Whether the start of the match is in the dictionary. -/
theorem dict_in (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : di < off) :
    (¬ (conv (di + m) : Int64).toInt ≤ d.data.size → Bad dst src dict) ∧ (¬ (0 ≤ (conv (conv dict.len + di - off) : Int64).toInt ∧ (conv (conv dict.len + di - off) : Int64).toInt ≤ dict.len.toInt ∧ dict.len.toInt ≤ dict.data.size) → Bad dst src dict) ∧
    (0 ≤ (conv (conv dict.len + di - off) : Int64).toInt → off.toNat ≤ dict.data.size + di.toNat ∧ (conv (conv dict.len + di - off) : Int64).toInt = dict.data.size + di.toNat - off.toNat) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := len_nat L z sp
  have h := UInt64.lt_iff_toNat_lt.1 h
  have a := add_u (a := conv dict.len) (b := di) (by rw [len_u]; omega); rw [len_u] at a
  have b := UInt64.toNat_sub (conv dict.len + di) off; rw [a] at b
  have c := conv_int (conv dict.len + di - off)
  rw [len64]
  refine ⟨fun q => bad_of z (DecGo.Len.short L (.inl (by rw [bytes_len]; omega))), fun q => bad_of z (DecGo.Len.short L (.inr ?_)), fun q => ?_⟩
  · rw [bytes_len]
    by_cases r : off.toNat ≤ dict.data.size + di.toNat
    · exfalso; have := sub_u (a := conv dict.len + di) (b := off) (by omega); omega
    · omega
  · by_cases r : off.toNat ≤ dict.data.size + di.toNat
    · have := sub_u (a := conv dict.len + di) (b := off) (by omega); omega
    · omega
theorem dict_put (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : di < off)
    (h1 : (conv (di + m) : Int64).toInt ≤ d.data.size) (h2 : 0 ≤ (conv (conv dict.len + di - off) : Int64).toInt)
    (p : Part part d (conv di) (conv (di + m))) (f : Part from_ dict (conv (conv dict.len + di - off)) dict.len) (c : Copy t part from_ i) (u : Put d' d t (conv di) (conv (di + m))) :
    (d'.data.size : Int) = dst.data.size ∧ (m - conv i = 0 → beforeSeq d' src dict si (di + conv i)) ∧
    (¬ m - conv i = 0 → inMatch d' src dict si (di + conv i) off (m - conv i) ∧ (di + conv i).toNat ≤ d'.data.size) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := len_nat L z sp
  obtain ⟨_, _, k⟩ := dict_in L z sp h
  obtain ⟨k1, k2⟩ := k h2
  have h := UInt64.lt_iff_toNat_lt.1 h
  obtain ⟨q1, q2, q3, q4⟩ := copy_at (by omega) (by omega) p f c u
  rw [len64] at q2 q4
  have ei : (conv i : UInt64).toNat = min m.toNat (off.toNat - di.toNat) := by rw [conv_int64_uint64]; omega
  have ea := add_u (a := di) (b := conv i) (by omega); have es := sub_u (a := m) (b := conv i) (by omega)
  have D := DecGo.Len.dict (n := (conv i : UInt64).toNat) (d' := bytes d') L h (by rw [bytes_len]; exact k1) (by rw [bytes_len]; omega) ei (by rw [bytes_len, bytes_len, q1])
    (fun j hj => by rw [get_bytes, get_bytes, q3 j (by omega)]) (fun j hj => by
      have := q4 j (by omega) (by omega)
      rw [g9, k2, Int.toNat_natCast, show ((dict.data.size : Int) + di.toNat - off.toNat).toNat = dict.data.size + di.toNat - off.toNat by omega] at this
      rw [get_bytes, get_bytes, this, bytes_len])
  have mz : m - conv i = 0 ↔ (conv i : UInt64).toNat = m.toNat := by rw [eq_u, w0, es]; omega
  refine ⟨by omega, fun e => ?_, fun e => ⟨?_, by omega⟩⟩
  · show DecGo.At _ _ _ _ _
    rw [ea]; exact D.1 (mz.1 e)
  · show DecGo.Rep _ _ _ _ _ _ _
    rw [ea, es]; exact D.2 (mt mz.2 e)
theorem no_dict (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : ¬ di < off) :
    inMatch d src dict si di off m ∧ di.toNat ≤ d.data.size := by
  have h := mt UInt64.lt_iff_toNat_lt.2 h
  exact ⟨DecGo.Len.rep L (by omega), (len_nat L z sp).2.1⟩

/-- What `omega` needs to know of the rest of a match, and the start of `expanded`. -/
theorem rep_nat (R : inMatch d src dict si di off m) (dz : di.toNat ≤ dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) :
    si.toNat ≤ src.data.size ∧ 1 ≤ off.toNat ∧ off.toNat ≤ 65535 ∧ off.toNat ≤ di.toNat ∧ m.toNat ≤ 19 + 255 * si.toNat ∧ (conv (di - off) : Int64).toInt = di.toNat - off.toNat := by
  obtain ⟨g1, g2, g3, g4, g5, _⟩ := R
  rw [bytes_len] at g1
  have := sub_u (a := di) (b := off) g4; have := small (x := di - off) (Nat.le_refl _) (by omega)
  exact ⟨g1, g2, g3, g4, g5, by omega⟩
theorem rep_in (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) :
    0 ≤ (conv (di - off) : Int64).toInt ∧ (conv (di - off) : Int64).toInt ≤ d.len.toInt ∧ d.len.toInt ≤ d.data.size := by
  have := rep_nat R dz sp; rw [len64]; omega
theorem doubled_first (R : inMatch d src dict si di off m) : doubled d di off off := ⟨DecGo.Reps.start, Nat.dvd_refl _, R.2.1⟩
theorem times (R : inMatch d src dict si di off m) (dz : di.toNat ≤ dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) :
    (off * (m / off)).toNat = off.toNat * (m.toNat / off.toNat) ∧ off.toNat * (m.toNat / off.toNat) ≤ m.toNat ∧ m.toNat - off.toNat * (m.toNat / off.toNat) < off.toNat ∧
    (off * (m / off) + off).toNat = off.toNat * (m.toNat / off.toNat) + off.toNat := by
  have g := rep_nat R dz sp
  have l := Nat.mul_div_le m.toNat off.toNat
  have d := Nat.mod_add_div m.toNat off.toNat; have := Nat.mod_lt m.toNat g.2.1
  have e : (off * (m / off)).toNat = off.toNat * (m.toNat / off.toNat) := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨e, l, by omega, ?_⟩
  rw [add_u] <;> rw [e]; omega

section
variable (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
  (e : Part E d (conv (di - off)) d.len)
include R z dz sp e
theorem double_bad (h : n ≤ off * (m / off) + off) (q : ¬ (0 ≤ (conv n : Int64).toInt ∧ (conv n : Int64).toInt ≤ E.data.size)) : Bad dst src dict := by
  have g := rep_nat R dz sp; have t := times R dz sp
  have h := UInt64.le_iff_toNat_le.1 h; have e := e.1; rw [len64] at e
  have := small (x := n) (Nat.le_refl _) (by omega)
  exact bad_of z (R.2.2.2.2.2.1 (by rw [bytes_len]; omega))
/-- One turn of the loop that doubles what is there. -/
theorem double_put (D : doubled d di off n) (q : 0 ≤ (conv n : Int64).toInt ∧ (conv n : Int64).toInt ≤ E.data.size) {zero : Int64} (z0 : zero.toInt = 0)
    {E' to : Slice UInt8} (e' : Part E' d (conv (di - off)) d.len) (p : Part to E (conv n) E.len) (f : Part from_ E' zero (conv n)) (c : Copy t to from_ i)
    {P P' : Slice UInt8} (pp : Part P d (conv (di - off)) d.len) (u : Put P' P t (conv n) P.len) (v : Put d' d P' (conv (di - off)) d.len) :
    (d'.data.size : Int) = dst.data.size ∧ inMatch d' src dict si di off m ∧ doubled d' di off (n * 2) ∧ (beyond d' (n * 2) + 1).toNat < (beyond d n + 1).toNat := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := rep_nat R dz sp
  have nn : (conv n : Int64).toInt = n.toNat := by have := conv_int n; omega
  obtain ⟨D1, D2, D3⟩ := D
  obtain ⟨e1, e2⟩ := e; obtain ⟨e1', e2'⟩ := e'; obtain ⟨p1, p2⟩ := pp
  rw [len64, g6] at e1 e1' p1
  have eo : ((di.toNat : Int) - off.toNat).toNat = di.toNat - off.toNat := by omega
  obtain ⟨p3, p4⟩ := p; obtain ⟨f1, f2⟩ := f; obtain ⟨c1, c2, c3⟩ := c; obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  rw [len64, nn] at p3; rw [nn, z0] at f1
  rw [g6, eo] at e2 e2' p2 v2; rw [nn, Int.toNat_natCast] at p4 u2; rw [z0] at f2; rw [len64] at u2 v2
  have n2 : (n * 2).toNat = n.toNat * 2 := by rw [UInt64.toNat_mul, w2]; exact Nat.mod_eq_of_lt (by omega)
  have le := Nat.le_of_dvd D3 D2
  have keep : ∀ k : Nat, k < di.toNat - off.toNat + n.toNat → d'.data[k]! = d.data[k]! := fun k hk => by
    rw [v2]; split
    · rw [u2, ite_eq_right (by omega), p2 _ (by omega)]; congr 1; omega
    · rfl
  have new : ∀ k : Nat, k < n.toNat → di.toNat - off.toNat + n.toNat + k < d.data.size → d'.data[di.toNat - off.toNat + n.toNat + k]! = d.data[di.toNat - off.toNat + k]! := fun k hk hk' => by
    rw [v2, ite_eq_left (by omega), u2, ite_eq_left (by omega), show di.toNat - off.toNat + n.toNat + k - (di.toNat - off.toNat) - n.toNat = k by omega,
      c3 _ (by omega), ite_eq_left (by omega), f2 _ (by omega), show (0 : Int).toNat + k = k by omega, e2' _ (by omega)]
  refine ⟨by omega, ?_, ⟨?_, by rw [n2]; exact Nat.dvd_mul_right_of_dvd D2 2, by omega⟩, ?_⟩
  · exact DecGo.Rep.same R (by rw [bytes_len, bytes_len, v1]) (fun j hj _ => by rw [get_bytes, get_bytes, keep j (by omega)]) (by rw [bytes_len]; omega)
  · rw [n2]
    exact DecGo.Reps.double D1 g2 D2 D3 (by rw [bytes_len, bytes_len, v1]) (by rw [bytes_len]; omega) (fun j hj => by rw [get_bytes, get_bytes, keep j hj])
      fun j hj hj' => by rw [bytes_len] at hj'; rw [get_bytes, get_bytes, new j hj hj']
  · show ((d'.data.size : Int) - (n * 2).toNat + 1).toNat < ((d.data.size : Int) - n.toNat + 1).toNat
    rw [n2]; omega
end

/-- Before the last copy, from `e`. -/
structure Last (dst src dict d : Slice UInt8) (si di off m : UInt64) (e : UInt64) : Prop where
  R : inMatch d src dict si di off m
  z : (d.data.size : Int) = dst.data.size
  le : m.toNat ≤ off.toNat
  ee : (conv e : Int64).toInt = e.toNat
  room : e.toNat + off.toNat ≤ d.data.size
  same : di.toNat + m.toNat ≤ d.data.size → ∀ k, k < off.toNat → d.data[di.toNat - off.toNat + k]! = d.data[e.toNat + k]!
  add : (di + m).toNat = di.toNat + m.toNat
  di0 : (conv di : Int64).toInt = di.toNat
  add' : (conv (di + m) : Int64).toInt = di.toNat + m.toNat
  m0 : (conv m : Int64).toInt = m.toNat
theorem last_once (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size)
    (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : ¬ off < m) : Last dst src dict d si di off m (di - off) := by
  have h := mt UInt64.lt_iff_toNat_lt.2 h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := rep_nat R dz sp
  have s := sub_u (a := di) (b := off) g4
  have a := add_u (a := di) (b := m) (by omega)
  have c := small (x := di + m) (Nat.le_refl _) (by omega)
  exact ⟨R, z, by omega, by omega, by omega, fun _ k _ => by rw [s], a, small (x := di) (Nat.le_refl _) (by omega), by omega, small (x := m) (Nat.le_refl _) (by omega)⟩
theorem last_of (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size)
    (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (D : doubled d di off n) (h : ¬ n ≤ off * (m / off) + off) :
    Last dst src dict d si (di + off * (m / off)) off (m - off * (m / off)) (di - off) := by
  have h := mt UInt64.le_iff_toNat_le.2 h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := rep_nat R dz sp
  obtain ⟨t1, t2, t3, t4⟩ := times R dz sp
  have s := sub_u (a := di) (b := off) g4
  have E := DecGo.Rep.reps R D.1 (by omega)
  have a := add_u (a := di) (b := off * (m / off)) (by omega)
  have b := sub_u (a := m) (b := off * (m / off)) (by omega)
  have a' := add_u (a := di + off * (m / off)) (b := m - off * (m / off)) (by omega)
  have c := small (x := di + off * (m / off)) (Nat.le_refl _) (by omega)
  have c' := small (x := di + off * (m / off) + (m - off * (m / off))) (Nat.le_refl _) (by omega)
  refine ⟨?_, z, by omega, by omega, by omega, fun q k hk => ?_, a', c, by omega, small (x := m - off * (m / off)) (Nat.le_refl _) (by omega)⟩
  · show DecGo.Rep _ _ _ _ _ _ _
    rw [a, b, t1]; exact E.1
  · have := E.2 (by rw [bytes_len]; omega) k hk
    rw [get_bytes, get_bytes] at this
    rw [a, t1, s]; exact UInt8.toBitVec_inj.1 this
theorem last_bad (X : Last dst src dict d si di off m lo) (h : ¬ (conv (di + m) : Int64).toInt ≤ d.data.size) : Bad dst src dict := by
  have := X.add'
  exact bad_of X.z (X.R.2.2.2.2.2.1 (by rw [bytes_len]; omega))
theorem last_put (X : Last dst src dict d si di off m lo) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : (conv (di + m) : Int64).toInt ≤ d.data.size) {zero : Int64} (z0 : zero.toInt = 0)
    (p : Part part d (conv di) (conv (di + m))) (e : Part E d (conv lo) d.len) (f : Part from_ E zero (conv m)) (c : Copy t part from_ i) (u : Put d' d t (conv di) (conv (di + m))) :
    (d'.data.size : Int) = dst.data.size ∧ beforeSeq d' src dict si (di + conv i) ∧ (di + conv i).toNat = di.toNat + m.toNat := by
  have k1 := X.add'; have k2 := X.di0; have k3 := X.m0; have k4 := X.z; have k5 := X.room; have k6 := X.le; have k7 := X.ee; have k8 := X.add
  obtain ⟨q1, q2, q3, q4⟩ := copy_at (by omega) (by omega) p f c u
  obtain ⟨e1, e2⟩ := e; rw [len64, k7] at e1; rw [k7, Int.toNat_natCast] at e2
  have ei : (conv i : UInt64).toNat = m.toNat := by rw [conv_int64_uint64]; omega
  have ei : conv i = m := UInt64.toNat_inj.1 ei
  refine ⟨by omega, ?_, by rw [ei, k8]⟩
  show DecGo.At _ _ _ _ _
  rw [ei, k8]
  refine DecGo.Rep.last X.R k6 (by rw [bytes_len]; omega) (by rw [bytes_len, bytes_len, q1]) (fun j hj => ?_) fun j hj => ?_
  · rw [get_bytes, get_bytes, q3 j (by omega)]
  · have := q4 j (by omega) (by omega)
    rw [k2, z0, Int.toNat_natCast, show (0 : Int).toNat + j = j by omega, e2 _ (by omega)] at this
    rw [get_bytes, get_bytes, this, X.same (by omega) j (by omega)]
/-! ### Where the ways through an `if` meet. `Q` is what `go2lean` says of a value that the loop returned. -/
section
variable {r r' : Option (Int64 × Slice UInt8)} {si' di' m' : UInt64} {Q : Option (Int64 × Slice UInt8) → Prop}
theorem lits_join (A : beforeSeq d src dict si di) (rn : r = none) (z : (d.data.size : Int) = dst.data.size)
    (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : si < conv src.len) (e : b = conv (src.data[(conv si : Int64).toInt.toNat]!))
    (J : ((0 : UInt64) < b >>> 4 ∧ ∃ (_ : PUnit) (r1 : Option (Int64 × Slice UInt8)) (s1 l1 : UInt64),
        ((b >>> 4 = 15 ∧ ∃ (r2 : Option (Int64 × Slice UInt8)) (s2 l2 : UInt64),
            ((r2 = none → (¬ true = true → inLits d src dict s2 di b l2) ∧ (true = true → beforeLits d src dict s2 di b l2 ∧ (0 : Int) < l2.toNat)) ∧ (¬ true = true → r2 = none) ∧ Q r2) ∧
              ¬ r2.isSome = true ∧ r1 = r2 ∧ s1 = s2 ∧ l1 = l2) ∨ ¬ b >>> 4 = 15 ∧ r1 = r ∧ s1 = si + 1 ∧ l1 = b >>> 4) ∧
        ∃ (_ : PUnit) (d1 : Slice UInt8),
          (((l1 ≤ 16 ∧ s1 + 16 < conv src.len) ∧ (conv (di + 16) : Int64).toInt ≤ d.data.size ∧
              (0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + 16) : Int64).toInt ∧ (conv (di + 16) : Int64).toInt ≤ d.data.size) ∧
              ∃ x, Part x d (conv di) (conv (di + 16)) ∧ (conv (s1 + 16) : Int64).toInt ≤ src.data.size ∧
                (0 ≤ (conv s1 : Int64).toInt ∧ (conv s1 : Int64).toInt ≤ (conv (s1 + 16) : Int64).toInt ∧ (conv (s1 + 16) : Int64).toInt ≤ src.data.size) ∧
                ∃ y, Part y src (conv s1) (conv (s1 + 16)) ∧ ∃ a t, Copy t x y a ∧ Put d1 d t (conv di) (conv (di + 16))) ∨
            ¬ (l1 ≤ 16 ∧ s1 + 16 < conv src.len) ∧ (conv (di + l1) : Int64).toInt ≤ d.data.size ∧
              (0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + l1) : Int64).toInt ∧ (conv (di + l1) : Int64).toInt ≤ d.data.size) ∧
              ∃ x, Part x d (conv di) (conv (di + l1)) ∧ (conv (s1 + l1) : Int64).toInt ≤ src.data.size ∧
                (0 ≤ (conv s1 : Int64).toInt ∧ (conv s1 : Int64).toInt ≤ (conv (s1 + l1) : Int64).toInt ∧ (conv (s1 + l1) : Int64).toInt ≤ src.data.size) ∧
                ∃ y, Part y src (conv s1) (conv (s1 + l1)) ∧ ∃ a t, Copy t x y a ∧ Put d1 d t (conv di) (conv (di + l1))) ∧
          d' = d1 ∧ r' = r1 ∧ si' = s1 + l1 ∧ di' = di + l1 ∧ m' = l1) ∨
      ¬ (0 : UInt64) < b >>> 4 ∧ d' = d ∧ r' = r ∧ si' = si + 1 ∧ di' = di ∧ m' = b >>> 4) :
    r' = none ∧ (d'.data.size : Int) = dst.data.size ∧ mid d' src dict si' di' b ∧ di.toNat ≤ di'.toNat := by
  have T := token A sp h e
  rcases J with ⟨l0, _, r1, s1, l1, K, _, d1, K', rfl, rfl, rfl, rfl, rfl⟩ | ⟨l0, rfl, rfl, rfl, rfl, rfl⟩
  · have ⟨L, rn', l1'⟩ : beforeLits d src dict s1 di b m' ∧ r' = none ∧ 0 < m' := by
      rcases K with ⟨q, r2, s2, l2, ⟨K, _⟩, n, rfl, rfl, rfl⟩ | ⟨q, rfl, rfl, rfl⟩
      · have n : r' = none := by cases r' with | none => rfl | some => exact absurd rfl n
        exact ⟨((K n).2 rfl).1, n, UInt64.lt_iff_toNat_lt.2 (Int.ofNat_lt.1 ((K n).2 rfl).2)⟩
      · exact ⟨T.2 q, rn, l0⟩
    refine ⟨rn', ?_⟩
    rcases K' with ⟨q, h1, _, x, p, h2, _, y, f, a, t, c, u⟩ | ⟨q, h1, _, x, p, h2, _, y, f, a, t, c, u⟩
    · have P := lits_put L z sp l1' (.inl ⟨q.1, q.2, rfl⟩) h1 h2 p f c u; exact ⟨P.1, P.2.1, by have := (lits_room L z sp l1' (.inr rfl)).2.2; omega⟩
    · have P := lits_put L z sp l1' (.inr rfl) h1 h2 p f c u; exact ⟨P.1, P.2.1, by have := (lits_room L z sp l1' (.inr rfl)).2.2; omega⟩
  · refine ⟨rn, z, lits_none (T.2 fun q => l0 ?_) l0, Nat.le_refl _⟩
    rw [q]; decide
theorem g' {x : UInt64} (h : x ≤ 16) : ¬ 19 ≤ x := fun k => by
  have h := UInt64.le_iff_toNat_le.1 h; have k := UInt64.le_iff_toNat_le.1 k; rw [w16] at h; rw [w19] at k; omega
theorem len_join (M : mid d src dict si di b) (rn : r = none) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (h : ¬ (conv src.len : UInt64) ≤ si) (p : Part part src (conv si) src.len) (q : (2 : Int) ≤ part.data.size ∧ isWord part off) (o : ¬ off = 0) {G : Prop}
    (J : (d' = d ∧ di' = di) ∧ ((b &&& 15) + 4 ≤ 16 ∧ ¬ G ∧ r' = r ∧ si' = si + 2 ∧ m' = (b &&& 15) + 4 ∨
      ¬ (b &&& 15) + 4 ≤ 16 ∧ ((19 ≤ (b &&& 15) + 4 ∧ ∃ (r2 : Option (Int64 × Slice UInt8)) (s2 m2 : UInt64),
          ((r2 = none → (¬ true = true → inLen d src dict s2 di off m2) ∧ (true = true → beforeMatch d src dict s2 di off m2)) ∧ (¬ true = true → r2 = none) ∧ Q r2) ∧
            ¬ r2.isSome = true ∧ r' = r2 ∧ si' = s2 ∧ m' = m2) ∨ ¬ 19 ≤ (b &&& 15) + 4 ∧ r' = r ∧ si' = si + 2 ∧ m' = (b &&& 15) + 4))) :
    r' = none ∧ (d'.data.size : Int) = dst.data.size ∧ beforeMatch d' src dict si' di' off m' ∧ di.toNat ≤ di'.toNat := by
  have O := (mid_off M z sp h p q).2.1 o
  obtain ⟨⟨rfl, rfl⟩, ⟨g, _, rfl, rfl, rfl⟩ | ⟨g, ⟨_, r2, s2, m2, ⟨K, _⟩, n, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩⟩⟩ := J
  · refine ⟨rn, z, O (g' g), Nat.le_refl _⟩
  · have n : r' = none := by cases r' with | none => rfl | some => exact absurd rfl n
    exact ⟨n, z, (K n).2 rfl, Nat.le_refl _⟩
  · exact ⟨rn, z, O k, Nat.le_refl _⟩
theorem dict_join (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (J : (di < off ∧ (0 ≤ (conv (conv dict.len + di - off) : Int64).toInt ∧ (conv (conv dict.len + di - off) : Int64).toInt ≤ dict.len.toInt ∧ dict.len.toInt ≤ dict.data.size) ∧
        ∃ x, Part x dict (conv (conv dict.len + di - off)) dict.len ∧ (conv (di + m) : Int64).toInt ≤ d.data.size ∧
          (0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + m) : Int64).toInt ∧ (conv (di + m) : Int64).toInt ≤ d.data.size) ∧
          ∃ y, Part y d (conv di) (conv (di + m)) ∧
            (0 ≤ (conv (conv dict.len + di - off) : Int64).toInt ∧ (conv (conv dict.len + di - off) : Int64).toInt ≤ dict.len.toInt ∧ dict.len.toInt ≤ dict.data.size) ∧
            ∃ w, Part w dict (conv (conv dict.len + di - off)) dict.len ∧ ∃ a t, Copy t y w a ∧ ∃ d1, Put d1 d t (conv di) (conv (di + m)) ∧
              ¬ m - conv a = 0 ∧ d' = d1 ∧ di' = di + conv a ∧ m' = m - conv a) ∨ ¬ di < off ∧ d' = d ∧ di' = di ∧ m' = m) :
    inMatch d' src dict si di' off m' ∧ (d'.data.size : Int) = dst.data.size ∧ di'.toNat ≤ dst.data.size ∧ di'.toNat + m'.toNat = di.toNat + m.toNat := by
  rcases J with ⟨h, h2, x, _, h1, _, y, p, _, w, f, a, t, c, d1, u, n, rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩
  · have ⟨P1, _, P2⟩ := dict_put L z sp h h1 h2.1 p f c u
    have ⟨P3, P4⟩ := P2 n
    refine ⟨P3, P1, by omega, ?_⟩
    have N := len_nat L z sp
    have := UInt64.toNat_sub m (conv a); have := UInt64.toNat_add di (conv a)
    have := P3.2.2.2.2.1; have := P3.1; rw [bytes_len] at this
    have := (conv a : UInt64).toNat_lt
    omega
  · have P := no_dict L z sp h
    exact ⟨P.1, z, by omega, rfl⟩
end
end internal.lz4block.DecSteps
