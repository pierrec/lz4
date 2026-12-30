import Lz4.Go.FastGo
/-! # `compressBlockCoreGo`: the steps of its loop -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len bytes_set)
open Fmt (b nib ext encSeq)
namespace internal.lz4block
set_option maxHeartbeats 1600000
section
variable {dst d src a a' : Slice UInt8} {t t' : Option (Slice UInt16)} {u u' : Option (Slice UInt32)} {si s r di an off lL tO mL st n e0 : Int64} {M m x y z : UInt64} {B : Bool}

/-! ### Where a turn starts -/
structure Top (dst d src : Slice UInt8) (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) (si di an : Int64) : Prop where
  z : (d.data.size : Int) + src.data.size < 281474976710624
  zd : (d.data.size : Int) = dst.data.size
  A : Arr t u
  T : Tab t u si.toInt
  V : valid d src 0 di an
  d0 : 0 ≤ di.toInt
  a0 : 0 ≤ an.toInt
  le : an.toInt ≤ si.toInt
  l : si.toInt < src.data.size - 14
  S : (src.len - 14).toInt = src.data.size - 14
theorem valid_of (H : holds d src t u si di an) : valid d src 0 di an ∧ 0 ≤ di.toInt ∧ 0 ≤ an.toInt ∧ an.toInt ≤ si.toInt := by
  have o := H.2
  have q : Lz4.Enc.Seqs (bytes src) 0 ((bytes d).take di.toInt.toNat) an.toInt.toNat := o.inv.seqs
  have k := q.le (Nat.zero_le _); rw [bytes_len] at k
  have e : di.toInt ≤ (bytes d).length := o.dile
  have f : an.toInt.toNat ≤ si.toInt.toNat := o.inv.anchor
  have := o.si0; have := o.di0; have := o.anchor0
  rw [bytes_len] at e
  exact ⟨⟨q, e, by omega, by omega⟩, by omega, by omega, by omega⟩
theorem top (P : ((14 < (src.data.size : Int) ∧ (dst.data.size : Int) + src.data.size < 281474976710624) ∧ sized t' u') ∧ unset u')
    (I : (((d.data.size : Int) = dst.data.size ∧ sized t u) ∧ ¬ u = none) ∧ holds d src t u si di an ∧ si.toInt ≤ 2 * (src.data.size : Int)) (l : si < src.len - 14) : Top dst d src t u si di an := by
  have p := P.1.1
  obtain ⟨⟨⟨i1, i2⟩, i3⟩, i4, i5⟩ := I
  obtain ⟨v, v1, v2, v3⟩ := valid_of i4
  have S := sn_len (src := src) (by omega)
  have l := lt64.1 l; rw [S] at l
  exact ⟨by omega, i1, ⟨i2, i3⟩, holds_tab ⟨i2, i3⟩ i4, v, v1, v2, v3, l, S⟩

/-! ### A candidate -/
theorem num8 : (8 : Int64).toInt = 8 := rfl
theorem plus (X : Top dst d src t u si di an) : (si + 1).toInt = si.toInt + 1 ∧ (si + 2).toInt = si.toInt + 2 ∧ (si + 1 + 1).toInt = si.toInt + 2 ∧ (si + 8).toInt = si.toInt + 8 := by
  have := X.a0; have := X.le; have := X.l; have := X.z
  have e : (si + 1).toInt = si.toInt + 1 := one (by omega) (by omega)
  exact ⟨e, by rw [add64, num2] <;> rw [num2] <;> omega, by rw [one (by omega) (by omega), e]; omega, by rw [add64, num8] <;> rw [num8] <;> omega⟩
/-- What `get` returned for `s`. -/
abbrev Got (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) (s r : Int64) : Prop :=
  (r.toInt < s.toInt ∧ s.toInt - 65536 ≤ r.toInt) ∧ ∀ q, q ≤ s.toInt → Tab t u q → 0 ≤ r.toInt ∨ r.toInt = s.toInt - 65536
abbrev Far (s r : Int64) : Prop := s - r ≤ 0 ∨ 65536 ≤ s - r
theorem near {q : Int} (c : ¬ Far s r) (G : Got t u s r) (T : Tab t u q) (l : q ≤ s.toInt) (s0 : 0 ≤ s.toInt) (h : s.toInt < 281474976710656) :
    (s - r).toInt = s.toInt - r.toInt ∧ 0 ≤ r.toInt ∧ 1 ≤ (s - r).toInt ∧ (s - r).toInt < 65536 ∧ (r + 4).toInt = r.toInt + 4 := by
  have g := G.1
  have o : (s - r).toInt = s.toInt - r.toInt := sub64 (by omega) (by omega)
  have c1 : ¬ (s - r).toInt ≤ (0 : Int64).toInt := fun h => c (.inl (le64.2 h))
  have c2 : ¬ (65536 : Int64).toInt ≤ (s - r).toInt := fun h => c (.inr (le64.2 h))
  rw [o, zero64] at c1; rw [o, num64k] at c2
  have w := G.2 q l T
  exact ⟨o, by omega, by omega, by omega, by rw [add64, num4] <;> rw [num4] <;> omega⟩
/-- The slice that a load of 4 or 8 bytes at `p` reads. -/
abbrev Cut (src a : Slice UInt8) (p : Int64) (n : Int64) : Prop :=
  (a.data.size : Int) = (p + n).toInt - p.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[p.toInt.toNat + k]!
abbrev Cand (src : Slice UInt8) (s r : Int64) (m : UInt64) (B : Bool) : Prop :=
  Far s r ∧ B = true ∨ ¬ Far s r ∧ ∃ a : Slice UInt8, Cut src a r 4 ∧ ∃ w : UInt32, w.toNat = Binary.valueOf false (a.data.toList.take 4) ∧ B = decide (¬ conv m = w)
theorem shr_bytes {k : UInt64} {j : Nat} (e : k.toNat = 8 * j) (h : j < 8) : (m >>> k).toNat = m.toNat / 256 ^ j := by
  rw [UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_mul]
/-- What is known where a match starts. -/
structure Hit (src : Slice UInt8) (an s off : Int64) : Prop where
  o1 : 1 ≤ off.toInt
  o2 : off.toInt < 65536
  o3 : off.toInt ≤ s.toInt
  le : an.toInt ≤ s.toInt
  l : s.toInt < src.data.size - 12
  eq : repeats src s off 4
theorem hit_of {q : Int} {j : Nat} (X : Top dst d src t' u' si di an) (C : Cut src a si 8) (hM : M.toNat = Binary.valueOf false (a.data.toList.take 8)) (hj : j ≤ 2)
    (es : s.toInt = si.toInt + j) (em : m.toNat = M.toNat / 256 ^ j) (G : Got t u s r) (T : Tab t u q) (l : q ≤ s.toInt) (D : Cand src s r m B) (h : ¬ B = true) : Hit src an s (s - r) := by
  have := X.a0; have := X.le; have := X.l; have := X.z
  rcases D with ⟨_, b⟩ | ⟨c, a', ⟨z4, e4⟩, w, hw, b⟩
  · exact absurd b h
  have E : conv m = w := by subst b; simpa using h
  obtain ⟨o, r0, o1, o2, r4⟩ := near c G T l (by omega) (by omega)
  have p8 := (plus X).2.2.2
  have C1 := C.1; have g := G.1
  refine ⟨o1, o2, by omega, by omega, by omega, fun i hi => ?_⟩
  have hi : i < 4 := hi
  have h1 := load_byte (src := src) (p := si.toInt.toNat) (k := j + i) (by omega) C.2 hM (by omega)
  have h2 := load_byte (src := src) (p := r.toInt.toNat) (by omega) e4 hw hi
  rw [← E, low_word hi, em, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← h1] at h2
  rw [show (s.toInt - (s - r).toInt).toNat + i = r.toInt.toNat + i by omega, show s.toInt.toNat + i = si.toInt.toNat + (j + i) by omega, UInt8.toNat_inj.1 h2]

/-! ### Backwards -/
abbrev Back (src : Slice UInt8) (an s off si lL tO mL : Int64) : Prop :=
  ((((an.toInt ≤ si.toInt ∧ si.toInt ≤ (src.len - 14).toInt + 1) ∧ lL.toInt = si.toInt - an.toInt) ∧ tO.toInt = si.toInt - off.toInt - 1) ∧ 0 ≤ tO.toInt + 1) ∧
    (4 ≤ mL.toInt ∧ si.toInt + mL.toInt = s.toInt + 4) ∧ repeats src si off mL
theorem back_first (S : (src.len - 14).toInt = src.data.size - 14) (z : (src.data.size : Int) < 281474976710656) (a0 : 0 ≤ an.toInt) (H : Hit src an s off) : Back src an s off s (s - an) (s - off - 1) 4 := by
  have := H.o1; have := H.o2; have := H.o3; have := H.le; have := H.l
  have e : (s - off).toInt = s.toInt - off.toInt := sub64 (by omega) (by omega)
  have e1 : (s - off - 1).toInt = s.toInt - off.toInt - 1 := by rw [sub64, e, num1] <;> rw [e, num1] <;> omega
  exact ⟨⟨⟨⟨⟨H.le, by omega⟩, sub64 (by omega) (by omega)⟩, e1⟩, by omega⟩, ⟨by decide, rfl⟩, H.eq⟩
theorem back_in (z : (src.data.size : Int) < 281474976710656) (S : (src.len - 14).toInt = src.data.size - 14) (a0 : 0 ≤ an.toInt) (o1 : 1 ≤ off.toInt) (K : Back src an s off si lL tO mL) (h : 0 < lL ∧ 0 ≤ tO) :
    (0 ≤ (si - 1).toInt ∧ (si - 1).toInt < src.data.size) ∧ (0 ≤ tO.toInt ∧ tO.toInt < src.data.size) ∧ (si - 1).toInt = si.toInt - 1 := by
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, _⟩ := K
  have h1 := lt64.1 h.1; have h2 := le64.1 h.2; rw [zero64] at h1 h2
  have e : (si - 1).toInt = si.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  omega
theorem back_next (z : (src.data.size : Int) < 281474976710656) (S : (src.len - 14).toInt = src.data.size - 14) (a0 : 0 ≤ an.toInt) (o1 : 1 ≤ off.toInt) (H : s.toInt < src.data.size - 12)
    (K : Back src an s off si lL tO mL) (h : 0 < lL ∧ 0 ≤ tO) (e : src.data[(si - 1).toInt.toNat]! = src.data[tO.toInt.toNat]!) :
    Back src an s off (si - 1) (lL - 1) (tO - 1) (mL + 1) ∧ (lL - 1).toInt.toNat < lL.toInt.toNat := by
  obtain ⟨_, _, e1⟩ := back_in z S a0 o1 K h
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, ⟨k6, k7⟩, k8⟩ := K
  have h1 := lt64.1 h.1; have h2 := le64.1 h.2; rw [zero64] at h1 h2
  have e2 : (lL - 1).toInt = lL.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  have e3 : (tO - 1).toInt = tO.toInt - 1 := by rw [sub64, num1] <;> rw [num1] <;> omega
  have e4 : (mL + 1).toInt = mL.toInt + 1 := one (by omega) (by omega)
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ⟨by omega, by omega⟩, fun k hk => ?_⟩, by omega⟩
  rw [e1, k4] at e
  rw [e1]
  cases k with
  | zero => rw [Nat.add_zero, Nat.add_zero, show si.toInt - 1 - off.toInt = si.toInt - off.toInt - 1 by omega]; exact e.symm
  | succ k =>
    have := k8 k (by omega)
    rw [show (si.toInt - 1 - off.toInt).toNat + (k + 1) = (si.toInt - off.toInt).toNat + k by omega, show (si.toInt - 1).toNat + (k + 1) = si.toInt.toNat + k by omega]; exact this

/-! ### Forwards -/
abbrev Fwd (src : Slice UInt8) (st e0 off si : Int64) : Prop := ((st.toInt ≤ si.toInt ∧ e0.toInt ≤ si.toInt) ∧ si.toInt ≤ (src.len - 14).toInt + 5) ∧ repeatsTo src st off si
theorem fwd_first (z : (src.data.size : Int) < 281474976710656) (S : (src.len - 14).toInt = src.data.size - 14) (a0 : 0 ≤ an.toInt) (l : s.toInt < src.data.size - 12)
    (K : Back src an s off si lL tO mL) : Fwd src (si + 4) (si + mL) off (si + mL) ∧ (si + 4).toInt = si.toInt + 4 := by
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, ⟨k6, k7⟩, k8⟩ := K
  have e1 : (si + 4).toInt = si.toInt + 4 := by rw [add64, num4] <;> rw [num4] <;> omega
  have e2 : (si + mL).toInt = si.toInt + mL.toInt := add64 (by omega) (by omega)
  refine ⟨⟨⟨⟨by omega, Int.le_refl _⟩, by omega⟩, fun k hk => ?_⟩, e1⟩
  rw [e1, show (si.toInt + 4 - 4 - off.toInt).toNat = (si.toInt - off.toInt).toNat by omega, show (si.toInt + 4 - 4).toNat = si.toInt.toNat by omega]
  exact k8 k (by omega)
theorem fwd_in (z : (src.data.size : Int) < 281474976710656) (S : (src.len - 14).toInt = src.data.size - 14) (s4 : 4 ≤ st.toInt) (o1 : 1 ≤ off.toInt) (o2 : off.toInt ≤ st.toInt - 4)
    (F : Fwd src st e0 off si) (h : si + 8 ≤ src.len - 14) : (0 ≤ si.toInt ∧ (si + 8).toInt = si.toInt + 8 ∧ si.toInt + 8 ≤ src.data.size - 14) ∧
      (0 ≤ (si - off).toInt ∧ (si - off).toInt = si.toInt - off.toInt ∧ (si - off + 8).toInt = si.toInt - off.toInt + 8) := by
  obtain ⟨⟨⟨f1, _⟩, f2⟩, _⟩ := F
  have e1 : (si + 8).toInt = si.toInt + 8 := by rw [add64, num8] <;> rw [num8] <;> omega
  have h := le64.1 h; rw [e1, S] at h
  have e2 : (si - off).toInt = si.toInt - off.toInt := sub64 (by omega) (by omega)
  have e3 : (si - off + 8).toInt = si.toInt - off.toInt + 8 := by rw [add64, e2, num8] <;> rw [e2, num8] <;> omega
  omega
theorem fwd_add {n : Nat} (z : (src.data.size : Int) < 281474976710656) (S : (src.len - 14).toInt = src.data.size - 14) (s4 : 4 ≤ st.toInt) (o1 : 1 ≤ off.toInt) (o2 : off.toInt ≤ st.toInt - 4)
    (F : Fwd src st e0 off si) (h : si + 8 ≤ src.len - 14) (C : Cut src a si 8) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 8))
    (C' : Cut src a' (si - off) 8) (hy : y.toNat = Binary.valueOf false (a'.data.toList.take 8)) (n8 : n ≤ 8) (es : s.toInt = si.toInt + n)
    (q : ∀ i, i < 8 * n → (x ^^^ y).toNat.testBit i = false) : Fwd src st e0 off s := by
  obtain ⟨⟨i1, i2, i3⟩, i4, i5, i6⟩ := fwd_in z S s4 o1 o2 F h
  obtain ⟨⟨⟨f1, f0⟩, f2⟩, f3⟩ := F
  have c1 := C.1; have c2 := C'.1
  refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun k hk => ?_⟩
  by_cases c : k < (si.toInt - st.toInt + 4).toNat
  · exact f3 k c
  · have ea := load_byte (n := 8) (k := k - (si.toInt - st.toInt + 4).toNat) (by omega) C.2 hx (by omega)
    have eb := load_byte (n := 8) (k := k - (si.toInt - st.toInt + 4).toNat) (by omega) C'.2 hy (by omega)
    rw [← same_byte q (by omega), ← ea] at eb
    rw [show (si - off).toInt.toNat + (k - (si.toInt - st.toInt + 4).toNat) = (st.toInt - 4 - off.toInt).toNat + k by omega,
      show si.toInt.toNat + (k - (si.toInt - st.toInt + 4).toNat) = (st.toInt - 4).toNat + k by omega] at eb
    exact UInt8.toNat_inj.1 eb

/-! ### The table after the stores of a turn -/
/-- What `put` did. -/
abbrev Stored (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) (s : Int64) (t' : Option (Slice UInt16)) (u' : Option (Slice UInt32)) : Prop :=
  Arr t' u' ∧ ∀ q : Int, s.toInt ≤ q → Tab t u q → Tab t' u' q
variable {t1 t2 t3 T : Option (Slice UInt16)} {u1 u2 u3 U : Option (Slice UInt32)} {r1 r2 r3 : Int64} {B1 : Bool} {h0 hh : UInt32}
theorem tab2 (X : Top dst d src t u si di an) (P1 : Stored t u si t1 u1) (P2 : Stored t1 u1 (si + 1) t2 u2) : Tab t2 u2 (si.toInt + 1) := by
  have := (plus X).1
  exact P2.2 _ (by omega) (P1.2 _ (by omega) (X.T.mono (by omega)))
theorem tab3 (X : Top dst d src t u si di an) (P1 : Stored t u si t1 u1) (P2 : Stored t1 u1 (si + 1) t2 u2) (P3 : Stored t2 u2 (si + 1 + 1) t3 u3) : Tab t3 u3 (si.toInt + 2) := by
  have := (plus X).2.2.1
  exact P3.2 _ (by omega) ((tab2 X P1 P2).mono (by omega))
theorem near3 (X : Top dst d src t u si di an) (P1 : Stored t u si t1 u1) (P2 : Stored t1 u1 (si + 1) t2 u2) (c : ¬ Far (si + 1 + 1) r) (G : Got t2 u2 (si + 2) r) :
    0 ≤ r.toInt ∧ (r + 4).toInt = r.toInt + 4 ∧ r.toInt < si.toInt + 2 := by
  obtain ⟨_, _, p3, _⟩ := plus X
  have := X.a0; have := X.le; have := X.l; have := X.z; have g := G.1
  rw [show si + 2 = si + 1 + 1 from Int64.toInt_inj.1 (by omega)] at G
  have N := near c G (tab2 X P1 P2) (by omega) (by omega) (by omega)
  omega
theorem hit (X : Top dst d src t u si di an) (C : Cut src a si 8) (hM : M.toNat = Binary.valueOf false (a.data.toList.take 8)) (G1 : Got t u si r1) (G2 : Got t u (si + 1) r2)
    (P1 : Stored t u si t1 u1) (P2 : Stored t1 u1 (si + 1) t2 u2) (D1 : Cand src si r1 M B1)
    (D : (B1 = true ∧ ∃ w : UInt32, (w.toNat : Int) < 65536 ∧ ∃ r3, Got t2 u2 (si + 2) r3 ∧ ∃ B2, Cand src (si + 1) r2 (M >>> 8) B2 ∧
        ((B2 = true ∧ ∃ t3 u3, Stored t2 u2 (si + 1 + 1) t3 u3 ∧ ∃ B3, Cand src (si + 1 + 1) r3 (M >>> 16) B3 ∧ ¬ B3 = true ∧ T = t3 ∧ U = u3 ∧ s = si + 1 + 1 ∧ hh = w ∧ off = si + 1 + 1 - r3) ∨
          ¬ B2 = true ∧ T = t2 ∧ U = u2 ∧ s = si + 1 ∧ hh = w ∧ off = si + 1 - r2)) ∨
      ¬ B1 = true ∧ T = t2 ∧ U = u2 ∧ s = si ∧ hh = h0 ∧ off = si - r1) : Hit src an s off ∧ Arr T U ∧ Tab T U (si.toInt + 2) ∧ si.toInt ≤ s.toInt := by
  obtain ⟨p1, p2, p3, _⟩ := plus X
  have W := tab2 X P1 P2
  rcases D with ⟨_, w, _, r3, G3, B2, D2, ⟨_, t3, u3, P3, B3, D3, h, rfl, rfl, rfl, _, rfl⟩ | ⟨h, rfl, rfl, rfl, _, rfl⟩⟩ | ⟨h, rfl, rfl, rfl, _, rfl⟩
  · rw [show si + 2 = si + 1 + 1 from Int64.toInt_inj.1 (by omega)] at G3
    exact ⟨hit_of (j := 2) X C hM (by omega) (by omega) (shr_bytes (by rfl) (by omega)) G3 W (by omega) D3 h, P3.1, tab3 X P1 P2 P3, by omega⟩
  · exact ⟨hit_of (j := 1) X C hM (by omega) (by omega) (shr_bytes (by rfl) (by omega)) G2 X.T (by omega) D2 h, P2.1, W.mono (by omega), by omega⟩
  · exact ⟨hit_of (j := 0) X C hM (by omega) (by omega) (by rw [Nat.pow_zero, Nat.div_one]) G1 X.T (by omega) D1 h, P2.1, W.mono (by omega), by omega⟩

/-! ### No match -/
theorem left_less {an' s' : Int64} (a0 : 0 ≤ an.toInt) (l : an.toInt ≤ src.data.size) (s0 : 0 ≤ si.toInt) (s2 : si.toInt ≤ 2 * src.data.size)
    (h : an' = an ∧ si.toInt < s'.toInt ∧ s'.toInt ≤ 2 * src.data.size ∨ an.toInt < an'.toInt ∧ an'.toInt ≤ src.data.size ∧ 0 ≤ s'.toInt) : (left src an' s').toNat < (left src an si).toNat := by
  show (((src.data.size : Int) - an'.toInt) * (2 * src.data.size + 2) + (2 * src.data.size - s'.toInt)).toNat < (((src.data.size : Int) - an.toInt) * (2 * src.data.size + 2) + (2 * src.data.size - si.toInt)).toNat
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3⟩
  · have m0 : 0 ≤ ((src.data.size : Int) - an'.toInt) * (2 * src.data.size + 2) := Int.mul_nonneg (by omega) (by omega)
    omega
  · have m : ((src.data.size : Int) - an'.toInt + 1) * (2 * src.data.size + 2) ≤ (src.data.size - an.toInt) * (2 * src.data.size + 2) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at m
    have m0 : 0 ≤ ((src.data.size : Int) - an'.toInt) * (2 * src.data.size + 2) := Int.mul_nonneg (by omega) (by omega)
    omega
theorem leap {w : Int64} (ew : w = si + 1 + 1) (X : Top dst d src t u si di an) (A : Arr T U) (W : Tab T U (si.toInt + 2)) :
    holds d src T U (w + ((2 : Int64) + (w - an) >>> 7)) di an ∧ (w + ((2 : Int64) + (w - an) >>> 7)).toInt ≤ 2 * src.data.size ∧
      (left src an (w + ((2 : Int64) + (w - an) >>> 7))).toNat < (left src an si).toNat := by
  have p := (plus X).2.2.1; rw [← ew] at p
  have := X.a0; have := X.le; have := X.l; have := X.z
  have e1 : (w - an).toInt = si.toInt + 2 - an.toInt := by rw [sub64, p] <;> rw [p] <;> omega
  have e2 : ((w - an) >>> 7).toInt = (si.toInt + 2 - an.toInt) / 128 := by
    show ((w - an).toBitVec.sshiftRight' ((7 : Int64).toBitVec.smod 64)).toInt = _
    rw [show (7 : Int64).toBitVec.smod 64 = 7#64 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show (w - an).toBitVec.toInt = (w - an).toInt from rfl, e1]; rfl
  have e3 : ((2 : Int64) + (w - an) >>> 7).toInt = 2 + (si.toInt + 2 - an.toInt) / 128 := by rw [add64, num2, e2] <;> rw [num2, e2] <;> omega
  have e4 : (w + ((2 : Int64) + (w - an) >>> 7)).toInt = si.toInt + 4 + (si.toInt + 2 - an.toInt) / 128 := by rw [add64, p, e3] <;> (try rw [p, e3]) <;> omega
  exact ⟨holds_of A (W.mono (by omega)) X.V X.d0 (by omega), by omega, left_less X.a0 (by omega) (by omega) (by omega) (.inl ⟨rfl, by omega, by omega⟩)⟩
end
end internal.lz4block
