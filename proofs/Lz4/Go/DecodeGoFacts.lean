import Lz4.Go.DecodeGoStep
import Lz4.Go.DictStep
/-! # `decodeBlockGo`: what its steps mean for the conditions that `go2lean` leaves -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block.DecSteps
/-- What `go2lean` keeps of a `return` in a loop. -/
abbrev Ret := Option (Int64 × Slice UInt8)
theorem meet_and {A B : Prop} (h : Lean.Order.meet A B) : A ∧ B := by rwa [Lean.Order.meet_prop_eq_and] at h
/-- In a turn of a loop, which has not returned. -/
theorem turn_is {E A C : Prop} {r : Ret} (h : Lean.Order.meet E ((r = none → A) ∧ (¬ false = true → r = none) ∧ C)) : E ∧ A ∧ r = none := by
  have h := meet_and h
  have n := h.2.2.1 (by decide)
  exact ⟨h.1, h.2.1 n, n⟩
theorem no_ret {r : Ret} {P : Prop} (h : r.isSome = true) (e : r = none) : P := by subst e; exact absurd h (by decide)

variable {dst src dict d d' part from_ t E E' P P' to : Slice UInt8} {si si' di di' b l m m' off n w lo s1 l1 : UInt64} {i lo' hi' : Int64} {r r1 : Ret}
/-- If it panics only when `src` is no block that fits. -/
theorem panicked {x : Option Int64} {B : Prop} {α : Type} {p : String} {a : α} (h : (true = true → (x.getD default).toInt = -2) ∧ B) (f : ¬ Bad dst src dict → False) :
    decoded dst src dict (Slice.lost p a dst) src dict (x.getD default) :=
  bad_ok (Classical.byContradiction f) (Slice.lost_data_size _ _ _) (h.1 rfl)
/-- After the loop, when it has returned, and when it has not. -/
theorem returns {a : Int64} {x : Option Int64} {A B C : Prop} (H : A ∧ B ∧ (match r with | none => True | some (ret, dst') => decoded dst src dict dst' src dict ret)) (e : r = some (a, d'))
    (f : C ∧ (¬ false = true → (x.getD default).toInt = ((some a).getD default).toInt)) : decoded dst src dict d' src dict (x.getD default) := by
  subst e; rw [Int64.toInt_inj.1 (f.2 (by decide))]; exact H.2.2
theorem ends {x : Option Int64} {B C : Prop} (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (H : (r = none → ((d.data.size : Int) = dst.data.size ∧ beforeSeq d src dict si di) ∧ (true = true → beyond src si ≤ 0)) ∧ B) (e : r = none)
    (f : C ∧ (¬ false = true → (x.getD default).toInt = ((some (conv di : Int64)).getD default).toInt)) : decoded dst src dict d src dict (x.getD default) :=
  done_ok (H.1 e).1.1 sp (H.1 e).1.2 ((H.1 e).2 rfl) (f.2 (by decide))
theorem next_less (z : (d.data.size : Int) = dst.data.size) (_ : beforeSeq d src dict si di) (z' : (d'.data.size : Int) = dst.data.size) (A : beforeSeq d' src dict si' di') (h : di.toNat < di'.toNat) :
    (beyond d' di').toNat < (beyond d di).toNat := by
  have := A.2.1; rw [bytes_len] at this
  show ((d'.data.size : Int) - di'.toNat).toNat < ((d.data.size : Int) - di.toNat).toNat
  omega
theorem seq_end (h : ¬ si < conv src.len) : beyond src si ≤ 0 := by
  have h := mt UInt64.lt_iff_toNat_lt.2 h; rw [len_u] at h
  show (src.data.size : Int) - si.toNat ≤ 0; omega
theorem copy_size {s : Slice UInt8} (c : Copy t part from_ i) (p : Part part s lo' hi') : (t.data.size : Int) = hi'.toInt - lo'.toInt := by rw [c.1]; exact p.1
theorem put_size {s : Slice UInt8} {x y : Int64} (u : Put P' P t x y) (p : Part P s lo' hi') : (P'.data.size : Int) = hi'.toInt - lo'.toInt := by rw [u.1]; exact p.1
/-- The same for a copy to the end of `P`, which is the same part of `s` as `E`. -/
theorem tail_size {s : Slice UInt8} {n x y : Int64} (c : Copy t to from_ i) (p : Part to E n E.len) (e : Part E s x y) (e' : Part P s x y) : (t.data.size : Int) = P.len.toInt - n.toInt := by
  have := copy_size c p; rw [len64] at this ⊢; have := e.1; have := e'.1; omega
theorem tail_in {s : Slice UInt8} {n x y : Int64} (p : Part to E n E.len) (e : Part E s x y) (e' : Part P s x y) : n.toInt ≤ P.len.toInt := by
  have := p.1; rw [len64] at this ⊢; have := e.1; have := e'.1; omega
theorem len_less {s : Slice UInt8} {A B C : Prop} (h : A ∧ B ∧ (s.data.size : Int) < s.len.toInt) : C := by have := len64 s; omega

/-- The literals, if it copies any. -/
theorem lits_two {Q : Ret → Prop} (A : beforeSeq d src dict si di) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : si < conv src.len)
    (e : b = conv (src.data[(conv si : Int64).toInt.toNat]!)) (l0 : (0 : UInt64) < b >>> 4)
    (K : (b >>> 4 = 15 ∧ ∃ (r2 : Ret) (s2 l2 : UInt64),
        ((r2 = none → (¬ true = true → inLits d src dict s2 di b l2) ∧ (true = true → beforeLits d src dict s2 di b l2 ∧ (0 : Int) < l2.toNat)) ∧ (¬ true = true → r2 = none) ∧ Q r2) ∧
          ¬ r2.isSome = true ∧ r1 = r2 ∧ s1 = s2 ∧ l1 = l2) ∨ ¬ b >>> 4 = 15 ∧ r1 = none ∧ s1 = si + 1 ∧ l1 = b >>> 4) :
    r1 = none ∧ beforeLits d src dict s1 di b l1 ∧ 0 < l1 := by
  rcases K with ⟨q, r2, s2, l2, ⟨K, _⟩, n, rfl, rfl, rfl⟩ | ⟨q, rfl, rfl, rfl⟩
  · have n : r1 = none := by cases r1 with | none => rfl | some => exact absurd rfl n
    exact ⟨n, ((K n).2 rfl).1, UInt64.lt_iff_toNat_lt.2 (Int.ofNat_lt.1 ((K n).2 rfl).2)⟩
  · exact ⟨rfl, (token A sp h e).2 q, l0⟩
/-- Both ways to copy `w` bytes of literals stay inside. -/
@[reducible] def Fits (d src : Slice UInt8) (si di w : UInt64) : Prop :=
  (conv (di + w) : Int64).toInt ≤ d.data.size ∧ (conv (si + w) : Int64).toInt ≤ src.data.size ∧ 0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + w) : Int64).toInt ∧
    0 ≤ (conv si : Int64).toInt ∧ (conv si : Int64).toInt ≤ (conv (si + w) : Int64).toInt
theorem lits_in (L : beforeLits d src dict si di b l) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (l0 : 0 < l) (h : l ≤ 16 ∧ si + 16 < conv src.len ∧ w = 16 ∨ w = l) (n : ¬ Bad dst src dict) : Fits d src si di w := by
  obtain ⟨a, b, c1, c2, c3, c4, _⟩ := lits_room L z sp l0 h
  exact ⟨Classical.not_not.1 (mt a n), Classical.not_not.1 (mt b n), c1, c2, c3, c4⟩
theorem lits_in16 (L : beforeLits d src dict si di b l) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (l0 : 0 < l) (h : l ≤ 16 ∧ si + 16 < conv src.len) (n : ¬ Bad dst src dict) : Fits d src si di 16 := lits_in (w := 16) L z sp l0 (.inl ⟨h.1, h.2, rfl⟩) n
theorem lits_all (L : beforeLits d src dict si di b l) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (l0 : 0 < l) (n : ¬ Bad dst src dict) : Fits d src si di l := lits_in (w := l) L z sp l0 (.inr rfl) n
theorem mid_two (M : mid d src dict si di b) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : ¬ (conv src.len : UInt64) ≤ si)
    (p : Part part src (conv si) src.len) (n : ¬ Bad dst src dict) : ¬ (part.data.size : Int) < 2 := fun q => n (mid_bad M z sp h p q)
theorem dict_ok (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (h : di < off) (n : ¬ Bad dst src dict) :
    (conv (di + m) : Int64).toInt ≤ d.data.size ∧ (0 ≤ (conv (conv dict.len + di - off) : Int64).toInt ∧ (conv (conv dict.len + di - off) : Int64).toInt ≤ dict.len.toInt ∧ dict.len.toInt ≤ dict.data.size) ∧
    0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + m) : Int64).toInt := by
  obtain ⟨a, b, _⟩ := dict_in L z sp h
  have := len_nat L z sp
  exact ⟨Classical.not_not.1 (mt a n), Classical.not_not.1 (mt b n), by omega, by omega⟩
theorem dict_less (L : beforeMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (e : m - n = 0) :
    di.toNat < (di + n).toNat := by
  have := len_nat L z sp
  have e : m = n := by
    have := eq_u.1 e; rw [UInt64.toNat_sub, w0] at this
    have := m.toNat_lt; have := n.toNat_lt
    exact eq_u.2 (by omega)
  subst e; omega
theorem rep_ok (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (e : Part E d (conv (di - off)) d.len) (h : n ≤ off * (m / off) + off) (nb : ¬ Bad dst src dict) :
    0 ≤ (conv n : Int64).toInt ∧ (conv n : Int64).toInt ≤ E.data.size ∧ E.len.toInt = E.data.size ∧ d.len.toInt = d.data.size := by
  have q := Classical.not_not.1 (mt (double_bad R z dz sp e h) nb)
  exact ⟨q.1, q.2, len64 _, len64 _⟩
/-- `double_put`, with what tells most about the slices first. -/
theorem double_next {zero : Int64} (_ : n ≤ off * (m / off) + off) (D : doubled d di off n) (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size)
    (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624) (z0 : zero.toInt = 0) (c : Copy t to from_ i) (p : Part to E (conv n) E.len) (f : Part from_ E' zero (conv n))
    (u : Put P' P t (conv n) P.len) (v : Put d' d P' (conv (di - off)) d.len) (e : Part E d (conv (di - off)) d.len) (e' : Part E' d (conv (di - off)) d.len) (pp : Part P d (conv (di - off)) d.len)
    (q : 0 ≤ (conv n : Int64).toInt ∧ (conv n : Int64).toInt ≤ E.len.toInt ∧ E.len.toInt ≤ E.data.size) :
    (d'.data.size : Int) = dst.data.size ∧ inMatch d' src dict si di off m ∧ doubled d' di off (n * 2) ∧ (beyond d' (n * 2) + 1).toNat < (beyond d n + 1).toNat :=
  double_put R z dz sp e D ⟨q.1, by omega⟩ z0 e' p f c pp u v
theorem last_join {Q : Prop} (R : inMatch d src dict si di off m) (z : (d.data.size : Int) = dst.data.size) (dz : di.toNat ≤ dst.data.size) (sp : (dst.data.size : Int) + src.data.size + dict.data.size < 281474976710624)
    (J : (off < m ∧ ∃ (_ : UInt64) (d1 : Slice UInt8) (n1 : UInt64), ((((d1.data.size : Int) = dst.data.size ∧ inMatch d1 src dict si di off m) ∧ doubled d1 di off n1) ∧
        (true = true → ¬ n1 ≤ off * (m / off) + off) ∧ Q) ∧ d' = d1 ∧ di' = di + off * (m / off) ∧ m' = m - off * (m / off)) ∨ ¬ off < m ∧ d' = d ∧ di' = di ∧ m' = m) :
    Last dst src dict d' si di' off m' (di - off) ∧ di'.toNat + m'.toNat = di.toNat + m.toNat := by
  rcases J with ⟨_, _, d1, n1, ⟨⟨⟨z1, R1⟩, D⟩, h, _⟩, rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩
  · have X := last_of R1 z1 dz sp D (h rfl)
    have t := times R dz sp; have g := rep_nat R dz sp
    refine ⟨X, ?_⟩
    rw [add_u (by omega), sub_u (by omega)]; omega
  · exact ⟨last_once R z dz sp h, rfl⟩
theorem last_ok (X : Last dst src dict d si di off m lo) (e : Part E d (conv lo) d.len) (n : ¬ Bad dst src dict) :
    (conv (di + m) : Int64).toInt ≤ d.data.size ∧ 0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + m) : Int64).toInt ∧ 0 ≤ (conv m : Int64).toInt ∧ (conv m : Int64).toInt ≤ E.data.size := by
  have k1 := X.add'; have k2 := X.di0; have k3 := X.m0; have k5 := X.room; have k6 := X.le; have k7 := X.ee; have k8 := e.1; rw [len64] at k8
  exact ⟨Classical.not_not.1 (mt (last_bad X) n), by omega, by omega, by omega, by omega⟩
theorem last_room (X : Last dst src dict d si di off m lo) (n : ¬ Bad dst src dict) :
    0 ≤ (conv di : Int64).toInt ∧ (conv di : Int64).toInt ≤ (conv (di + m) : Int64).toInt ∧ (conv (di + m) : Int64).toInt ≤ d.data.size := by
  have k1 := X.add'; have k2 := X.di0
  exact ⟨by omega, by omega, Classical.not_not.1 (mt (last_bad X) n)⟩
theorem last_from (X : Last dst src dict d si di off m lo) : 0 ≤ (conv lo : Int64).toInt ∧ (conv lo : Int64).toInt ≤ d.len.toInt ∧ d.len.toInt ≤ d.data.size := by
  have k5 := X.room; have k7 := X.ee; rw [len64]; omega
end internal.lz4block.DecSteps
