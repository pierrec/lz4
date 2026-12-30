import Lz4.Go.FastGoStep
/-! # `compressBlockCoreGo`: how it writes a sequence -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len bytes_set)
open Fmt (b nib ext encSeq)
namespace internal.lz4block
set_option maxHeartbeats 1600000
section
variable {dst d src a c o1 o2 : Slice UInt8} {t : Option (Slice UInt16)} {u : Option (Slice UInt32)} {si s di an p e off lL mL m0 tO q l : Int64} {v w : UInt8}
theorem byte_at {i : Nat} (h : i < src.data.size) : (bytes src).getD i 0 = (src.data[i]!).toBitVec := by
  rw [List.getD_eq_getElem?_getD, Bridge.getD_at, ite_eq_left h]; rfl
/-- The match that ends at `e`. -/
abbrev Mt (p e off : Int64) : Int × Int × Int := (p.toInt, e.toInt - p.toInt, off.toInt)
/-- The sequence that a turn writes: literals from `an` to `p`, and a match from there to `e`. -/
structure Sq (dst d src : Slice UInt8) (di an p e off lL mL : Int64) : Prop where
  z : (d.data.size : Int) + src.data.size < 281474976710624
  zd : (d.data.size : Int) = dst.data.size
  d0 : 0 ≤ di.toInt
  a0 : 0 ≤ an.toInt
  S : HcGo.From [] (bytes src) 0 ((bytes d).take di.toInt.toNat) an.toInt.toNat
  le : an.toInt ≤ p.toInt
  L : lL.toInt = p.toInt - an.toInt
  M : mL.toInt = e.toInt - p.toInt - 4
  m4 : 4 ≤ e.toInt - p.toInt
  pl : p.toInt + 13 ≤ src.data.size
  el : e.toInt + 9 ≤ src.data.size
  f1 : 1 ≤ off.toInt
  f2 : off.toInt < 65536
  ok : (HcGo.M (Mt p e off)).Ok (bytes src)
theorem from_nil {enc : List (BitVec 8)} {n : Nat} : HcGo.From [] (bytes src) 0 enc n ↔ Lz4.Enc.Seqs (bytes src) 0 enc n := by
  constructor
  · rintro ⟨_, rfl, h⟩; exact h
  · intro h; exact ⟨_, rfl, h⟩
theorem sq (X : Top dst d src t u si di an) (H : Hit src an s off) (K : Back src an s off p lL tO m0) (F : Fwd src (p + 4) (p + m0) off e) : Sq dst d src di an p e off lL (e - (p + 4)) := by
  have z := X.z; have S := X.S; have a0 := X.a0; have hl := H.l; have h1 := H.o1; have h2 := H.o2
  have e4 := (fwd_first (by omega) S a0 hl K).2
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, ⟨k6, k7⟩, k8⟩ := K
  obtain ⟨⟨⟨f1, _⟩, f2⟩, f3⟩ := F
  have M : (e - (p + 4)).toInt = e.toInt - p.toInt - 4 := by rw [sub64, e4] <;> (try rw [e4]) <;> omega
  refine ⟨z, X.zd, X.d0, a0, from_nil.2 X.V.1, k1, k3, M, by omega, by omega, by omega, h1, h2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · show 4 ≤ (e.toInt - p.toInt).toNat; omega
  · show 1 ≤ off.toInt.toNat; omega
  · show off.toInt.toNat ≤ 65535; omega
  · show off.toInt.toNat ≤ p.toInt.toNat; omega
  · have hi : i < (e.toInt - p.toInt).toNat := hi
    show (bytes src).getD (p.toInt.toNat + i) 0 = (bytes src).getD (p.toInt.toNat + i - off.toInt.toNat) 0
    have := f3 i (by omega)
    rw [e4, show (p.toInt + 4 - 4 - off.toInt).toNat + i = p.toInt.toNat + i - off.toInt.toNat by omega, show (p.toInt + 4 - 4).toNat + i = p.toInt.toNat + i by omega] at this
    rw [byte_at (by omega), byte_at (by omega), this]
  · show p.toInt.toNat + 12 ≤ (bytes src).length; rw [bytes_len]; omega
  · show p.toInt.toNat + (e.toInt - p.toInt).toNat + 5 ≤ (bytes src).length; rw [bytes_len]; omega

/-! ### Where it gives up -/
theorem from_tight (h : HcGo.Tight (bytes c) (bytes src) ([] : List (BitVec 8)).length 0) (z : c.data.size = d.data.size) : short d src := by
  simp only [HcGo.Tight, bytes_len, List.length_nil] at h
  show d.data.size < Lz4.Enc.bound (src.data.size - Int64.toInt 0 |>.toNat)
  simp only [Lz4.Enc.bound, zero64]; omega
theorem Sq.no_token (Q : Sq dst d src di an p e off lL mL) (h : d.len ≤ di) (z : (c.data.size : Int) = dst.data.size) : short c src := by
  have h := le64.1 h; rw [len64] at h
  have := Q.zd; have k := (from_nil.1 Q.S).le (Nat.zero_le _); rw [bytes_len] at k
  have q := (from_nil.1 Q.S).size; rw [List.length_take, bytes_len] at q
  have := Q.a0; have := Q.d0
  show c.data.size < Lz4.Enc.bound (src.data.size - (0 : Int64).toInt.toNat)
  simp only [Lz4.Enc.bound, zero64, Int.toNat_zero]; omega

/-! ### The token and the length of the literals -/
abbrev Tok (v : UInt8) (mL : Int64) : Prop := mL < 15 ∧ v = conv mL ∨ ¬ mL < 15 ∧ v = 15
theorem Sq.tok (Q : Sq dst d src di an p e off lL mL) (h : Tok v mL) : v = UInt8.ofNat (nib mL.toInt.toNat) := by
  have := Q.M; have := Q.m4
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact low_small (by omega) h
  · exact low_big h
abbrev Put (c d : Slice UInt8) (n : Int64) (v : UInt8) : Prop := c.data.size = d.data.size ∧ ∀ k : Nat, c.data[k]! = if k = n.toInt.toNat then v else d.data[k]!
/-- `c[:q]` ends after the length of the literals. -/
abbrev Hdr (dst c src : Slice UInt8) (q an lL mL : Int64) : Prop := (0 ≤ q.toInt ∧ q.toInt ≤ c.data.size ∧ (c.data.size : Int) = dst.data.size) ∧
  HcGo.Head (bytes c) [] (bytes src) 0 q.toInt.toNat an.toInt.toNat lL.toInt.toNat mL.toInt.toNat
theorem Sq.next (Q : Sq dst d src di an p e off lL mL) (h : ¬ d.len ≤ di) : di.toInt < d.data.size ∧ (di + 1).toInt = di.toInt + 1 := by
  have h := room h; have := Q.z; have := Q.d0
  exact ⟨h, one (by omega) (by omega)⟩
theorem Sq.few (Q : Sq dst d src di an p e off lL mL) (h : ¬ d.len ≤ di) (T : Tok v mL) (l : lL < 15) (P : Put a d di (v ||| conv (lL <<< 4))) : Hdr dst a src (di + 1) an lL mL := by
  have := Q.L; have := Q.le; have d0 := Q.d0; have := Q.zd
  obtain ⟨n1, n2⟩ := Q.next h
  have p1 := P.1
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  rw [bytes_set P.1 P.2, nibs (Q.tok T) (high_small (by omega) l), n2, show (di.toInt + 1).toNat = di.toInt.toNat + 1 by omega]
  have l := lt64.1 l; rw [c15] at l
  exact HcGo.head_small Q.S (by rw [bytes_len]; omega) (by omega)
theorem Sq.lit_first (Q : Sq dst d src di an p e off lL mL) (h : ¬ d.len ≤ di) (T : Tok v mL) (l : ¬ lL < 15) (P : Put a d di (v ||| 240)) :
    (a.data.size : Int) = dst.data.size ∧ literalRun a src (di + 1) an lL mL (lL - 15) := by
  have := Q.L; have := Q.M; have := Q.m4; have := Q.le; have d0 := Q.d0; have a0 := Q.a0; have := Q.zd; have := Q.z; have := Q.pl
  obtain ⟨n1, n2⟩ := Q.next h
  have p1 := P.1
  refine ⟨by omega, ?_⟩
  have l' := mt lt64.2 l; rw [c15] at l'
  have R := HcGo.lit_start (mLen := mL.toInt.toNat) (lLen := lL.toInt.toNat) Q.S (by rw [bytes_len]; omega) (by omega)
  rw [← nibs (Q.tok T) (high_big l), ← bytes_set P.1 P.2] at R
  have e5 : (lL - 15).toInt = ((lL.toInt.toNat - 15 : Nat) : Int) := by rw [sub64, c15] <;> (try rw [c15]) <;> omega
  rw [← e5, show ((di.toInt.toNat + 1 : Nat) : Int) = (di + 1).toInt by omega, show ((an.toInt.toNat : Nat) : Int) = an.toInt by omega,
    show ((lL.toInt.toNat : Nat) : Int) = lL.toInt by omega, show ((mL.toInt.toNat : Nat) : Int) = mL.toInt by omega] at R
  exact R
theorem run_in {q : Int64} (q0 : 0 ≤ q.toInt) (h : ¬ c.len ≤ q) : 0 ≤ q.toInt ∧ q.toInt < c.data.size := ⟨q0, room h⟩
theorem lit_pos (R : literalRun c src q an lL mL l) : 0 ≤ q.toInt := R.1
theorem lt_in {q : Int64} (q0 : 0 ≤ q.toInt) (h : q < c.len) : 0 ≤ q.toInt ∧ q.toInt < c.data.size := by have h := lt64.1 h; rw [len64] at h; exact ⟨q0, h⟩
theorem Sq.lit_next (Q : Sq dst d src di an p e off lL mL) (z : (c.data.size : Int) = dst.data.size) (R : literalRun c src q an lL mL l) (h : 255 ≤ l ∧ q < c.len) (P : Put a c q 255) :
    (a.data.size : Int) = dst.data.size ∧ literalRun a src (q + 1) an lL mL (l - 255) := by
  have := Q.zd; have := Q.z; have p1 := P.1; have g := lt_in R.1 h.2
  have h1 := le64.1 h.1; rw [c255] at h1
  have := l.toInt_lt
  refine ⟨by omega, ?_⟩
  show HcGo.LitRun _ _ _ _ _ _ _ _ _
  rw [one g.1 (by omega), bytes_set P.1 P.2, show (l - 255).toInt = l.toInt - 255 by rw [sub64, c255] <;> rw [c255] <;> omega]
  exact HcGo.lit_step R (by rw [bytes_len]; exact g.2) h1
theorem small_left (h : ¬ (255 ≤ l ∧ q < c.len)) (r : ¬ c.len ≤ q) : l.toInt < 255 := by
  have r := room r
  refine Int.not_le.1 fun x => h ⟨le64.2 x, lt64.2 (by rw [len64]; exact r)⟩
theorem Sq.lit_last (Q : Sq dst d src di an p e off lL mL) (z : (c.data.size : Int) = dst.data.size) (R : literalRun c src q an lL mL l) (h : ¬ (255 ≤ l ∧ q < c.len)) (r : ¬ c.len ≤ q)
    (P : Put a c q (conv l)) : Hdr dst a src (q + 1) an lL mL := by
  have := Q.zd; have := Q.z; have p1 := P.1; have g := run_in R.1 r; have s := small_left h r; have l0 : 0 ≤ l.toInt := R.2.2.1
  have e1 := one g.1 (by omega)
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  rw [e1, bytes_set P.1 P.2, byte_small l0 (by omega), show (q.toInt + 1).toNat = q.toInt.toNat + 1 by omega]
  exact HcGo.lit_end R (by rw [bytes_len]; exact g.2) s
theorem Sq.no_lit (Q : Sq dst d src di an p e off lL mL) (z : (c.data.size : Int) = dst.data.size) (R : literalRun c src q an lL mL l) (h : c.len ≤ q) : short c src := by
  have h := le64.1 h; rw [len64] at h
  have := Q.L; have := Q.pl; have := R.1
  exact from_tight (HcGo.LitRun.short R (by rw [bytes_len]; omega) (by rw [bytes_len]; exact h)) rfl

/-! ### The literals and the offset -/
theorem Sq.nums (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) :
    (q + lL).toInt = q.toInt + lL.toInt ∧ (an + lL).toInt = p.toInt ∧ (q + (lL + 2)).toInt = q.toInt + lL.toInt + 2 ∧ (q + (lL + 2) - 2).toInt = q.toInt + lL.toInt ∧
      (q + (lL + 2) - 1).toInt = q.toInt + lL.toInt + 1 ∧ 0 ≤ lL.toInt := by
  have := Q.L; have := Q.le; have := Q.zd; have := Q.z; have := Q.pl; have := Q.a0
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := H
  obtain ⟨g1, g2, g3, _⟩ := places (q := q) (L := lL) h1 (by omega) (by omega) (by omega)
  exact ⟨add64 (by omega) (by omega), by rw [add64] <;> omega, g1, g2, g3, by omega⟩
theorem Sq.cut (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) (h : ¬ c.len < q + lL) :
    (0 ≤ q.toInt ∧ q.toInt ≤ (q + lL).toInt ∧ (q + lL).toInt ≤ c.data.size) ∧ 0 ≤ an.toInt ∧ an.toInt ≤ (an + lL).toInt ∧ (an + lL).toInt ≤ src.data.size := by
  obtain ⟨n1, n2, _, _, _, n6⟩ := Q.nums H
  have h := mt lt64.2 h; rw [len64] at h
  have := Q.a0; have := Q.le; have := Q.pl; have := H.1.1
  omega
theorem Sq.no_copy (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) (h : c.len < q + lL) (z : a.data.size = c.data.size) : short a src := by
  obtain ⟨n1, n2, _, _, _, n6⟩ := Q.nums H
  have h := lt64.1 h; rw [len64] at h
  have := Q.L; have := Q.pl; have := H.1.1; have := Q.a0
  exact from_tight (HcGo.Head.short H.2 (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)) z.symm
theorem Sq.no_off (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) (z : a.data.size = c.data.size) (h : a.len < q + (lL + 2)) : short a src := by
  obtain ⟨_, n2, n3, _, _, n6⟩ := Q.nums H
  have h := lt64.1 h; rw [len64] at h
  have := Q.L; have := Q.pl; have := H.1.1; have := Q.a0
  exact from_tight (HcGo.Head.short H.2 (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)) z.symm
theorem Sq.off_in (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) (z : a.data.size = c.data.size) (h : ¬ a.len < q + (lL + 2)) :
    (0 ≤ (q + (lL + 2) - 2).toInt ∧ (q + (lL + 2) - 2).toInt < a.data.size) ∧ 0 ≤ (q + (lL + 2) - 1).toInt ∧ (q + (lL + 2) - 1).toInt < a.data.size := by
  obtain ⟨_, _, n3, n4, n5, n6⟩ := Q.nums H
  have h := mt lt64.2 h; rw [len64] at h
  have := H.1.1
  omega
theorem byte_low {x : Int64} (h : 0 ≤ x.toInt) : (conv x : UInt8).toBitVec = b (x.toInt.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  show (conv x : UInt8).toNat = _
  rw [conv8]; simp only [b, BitVec.toNat_ofNat]; omega
theorem byte_high {x : Int64} (h : 0 ≤ x.toInt) (l : x.toInt < 65536) : (conv (x >>> 8) : UInt8).toBitVec = b (x.toInt.toNat / 256) := by
  have e : (x >>> 8).toInt = x.toInt / 256 := by
    show (x.toBitVec.sshiftRight' ((8 : Int64).toBitVec.smod 64)).toInt = _
    rw [show (8 : Int64).toBitVec.smod 64 = 8#64 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  apply BitVec.eq_of_toNat_eq
  show (conv (x >>> 8) : UInt8).toNat = _
  rw [conv8, e]; simp only [b, BitVec.toNat_ofNat]; omega
/-- `c[:q]` ends after the offset. -/
abbrev Offs (dst c src : Slice UInt8) (q p e off : Int64) : Prop := (0 ≤ q.toInt ∧ q.toInt ≤ c.data.size ∧ (c.data.size : Int) = dst.data.size) ∧
  HcGo.Pre ((bytes c).take q.toInt.toNat) [] (bytes src) 0 (HcGo.M (Mt p e off))
theorem Sq.offs (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) (C : copied a c src q an lL) (h : ¬ a.len < q + (lL + 2))
    (P1 : Put o1 a (q + (lL + 2) - 2) (conv off)) (P2 : Put o2 o1 (q + (lL + 2) - 1) (conv (off >>> 8))) : Offs dst o2 src (q + (lL + 2)) p e off := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Q.nums H
  have h := mt lt64.2 h; rw [len64] at h
  have L := Q.L; have M := Q.M; have := Q.m4; have := Q.pl; have := Q.a0; have := Q.le; have h1 := H.1; have c1 := C.1; have p1 := P1.1; have p2 := P2.1
  have f1 := Q.f1; have f2 := Q.f2
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  have G := H.2
  have ep : (HcGo.M (Mt p e off)).pos = p.toInt.toNat := rfl
  have el : (HcGo.M (Mt p e off)).len = (e.toInt - p.toInt).toNat := rfl
  have eo : (HcGo.M (Mt p e off)).off = off.toInt.toNat := rfl
  have lp : lL.toInt.toNat = (HcGo.M (Mt p e off)).pos - an.toInt.toNat := by rw [ep]; omega
  rw [show mL.toInt.toNat = (HcGo.M (Mt p e off)).len - 4 by rw [el]; omega] at G
  have K : (bytes a).take (q.toInt.toNat + lL.toInt.toNat) = (bytes c).take q.toInt.toNat ++ Lz4.Enc.piece (bytes src) an.toInt.toNat lL.toInt.toNat := by
    refine bytes_piece C.1 (by omega) (by omega) fun k => ?_
    rw [C.2]
    by_cases x : q.toInt ≤ k ∧ (k : Int) < q.toInt + lL.toInt
    · rw [ite_eq_left x, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right x, ite_eq_right (by omega)]
  rw [lp] at G K
  have R := HcGo.head_pre G (by rw [ep]; omega) Q.ok K (by rw [bytes_len, ← lp]; omega)
  rw [← lp, eo, ← byte_low (by omega), ← byte_high (by omega) f2] at R
  rw [bytes_set P2.1 P2.2, bytes_set P1.1 P1.2, n3, n4, n5, show (q.toInt + lL.toInt).toNat = q.toInt.toNat + lL.toInt.toNat by omega,
    show (q.toInt + lL.toInt + 1).toNat = q.toInt.toNat + lL.toInt.toNat + 1 by omega, show (q.toInt + lL.toInt + 2).toNat = q.toInt.toNat + lL.toInt.toNat + 2 by omega]
  exact R

/-! ### The rest of the match length -/
theorem match_ends (Q : Sq dst d src di an p e off lL mL) : (HcGo.M (Mt p e off)).pos + (HcGo.M (Mt p e off)).len = e.toInt.toNat := by
  have := Q.a0; have := Q.le; have := Q.m4
  show p.toInt.toNat + (e.toInt - p.toInt).toNat = _; omega
theorem valid_from {n : Int64} (Q : Sq dst d src di an p e off lL mL) (h : HcGo.From [] (bytes src) 0 ((bytes c).take n.toInt.toNat) ((HcGo.M (Mt p e off)).pos + (HcGo.M (Mt p e off)).len))
    (l : n.toInt ≤ c.data.size) : valid c src 0 n e := by
  rw [match_ends Q] at h
  have := Q.a0; have := Q.le; have := Q.m4; have := Q.el
  exact ⟨from_nil.1 h, l, by omega, by omega⟩
theorem Sq.small (Q : Sq dst d src di an p e off lL mL) (O : Offs dst c src q p e off) (h : ¬ 15 ≤ mL) : valid c src 0 q e := by
  have h := mt le64.2 h; rw [c15] at h
  have := Q.M; have := Q.m4
  exact valid_from Q (HcGo.match_small O.2 (by show (e.toInt - p.toInt).toNat < 19; omega)) O.1.2.1
theorem Sq.len_first (Q : Sq dst d src di an p e off lL mL) (O : Offs dst c src q p e off) (h : 15 ≤ mL) : lengthRun c src e q (mL - 15) := by
  have h := le64.1 h; rw [c15] at h
  have := Q.M; have := Q.m4; have := Q.el; have := Q.a0; have := Q.le; have := Q.f1; have := Q.z
  have R := HcGo.match_start (m := Mt p e off) O.2 (by rw [bytes_len]; have := O.1; omega) (by show 19 ≤ e.toInt - p.toInt; omega)
  refine ⟨Mt p e off, ⟨by show 0 ≤ p.toInt; omega, by show 0 ≤ e.toInt - p.toInt; omega, by show 0 ≤ off.toInt; omega⟩, by show p.toInt + (e.toInt - p.toInt) = _; omega, ?_⟩
  rw [show ((q.toInt.toNat : Nat) : Int) = q.toInt by have := O.1; omega] at R
  rw [show (mL - 15).toInt = e.toInt - p.toInt - 19 by rw [sub64, c15] <;> (try rw [c15]) <;> omega]
  exact R
theorem len_pos (R : lengthRun c src e q l) : 0 ≤ q.toInt := by obtain ⟨_, _, _, r, _⟩ := R; exact r
theorem Sq.len_next (Q : Sq dst d src di an p e off lL mL) (z : (c.data.size : Int) = dst.data.size) (R : lengthRun c src e q l) (h : 255 ≤ l ∧ q < c.len) (P : Put a c q 255) :
    (a.data.size : Int) = dst.data.size ∧ lengthRun a src e (q + 1) (l - 255) := by
  have := Q.zd; have := Q.z; have p1 := P.1
  obtain ⟨m, m1, m2, R⟩ := R
  have g := lt_in R.1 h.2
  have h1 := le64.1 h.1; rw [c255] at h1
  have := l.toInt_lt
  refine ⟨by omega, m, m1, m2, ?_⟩
  rw [one g.1 (by omega), bytes_set P.1 P.2, show (l - 255).toInt = l.toInt - 255 by rw [sub64, c255] <;> rw [c255] <;> omega]
  exact HcGo.match_step R (by rw [bytes_len]; exact g.2) h1
theorem Sq.len_last (Q : Sq dst d src di an p e off lL mL) (z : (c.data.size : Int) = dst.data.size) (R : lengthRun c src e q l) (h : ¬ (255 ≤ l ∧ q < c.len)) (r : ¬ c.len ≤ q)
    (P : Put a c q (conv l)) : valid a src 0 (q + 1) e ∧ 0 ≤ (q + 1).toInt := by
  have := Q.zd; have := Q.z; have p1 := P.1
  obtain ⟨m, m1, m2, R⟩ := R
  have g := run_in R.1 r; have s := small_left h r; have l0 : 0 ≤ l.toInt := R.2.1
  have e1 := one g.1 (by omega)
  have W := HcGo.match_end R (by rw [bytes_len]; exact g.2) s
  have := Q.a0; have := Q.le; have := Q.m4; have := Q.el
  have k1 := m1.1; have k2 := m1.2.1
  rw [show (HcGo.M m).pos + (HcGo.M m).len = e.toInt.toNat by show m.1.toNat + m.2.1.toNat = _; omega] at W
  refine ⟨⟨?_, by omega, by omega, by omega⟩, by omega⟩
  rw [e1, bytes_set P.1 P.2, byte_small l0 (by omega), show (q.toInt + 1).toNat = q.toInt.toNat + 1 by omega]
  exact from_nil.1 W
theorem Sq.no_len (R : lengthRun c src e q l) (h : c.len ≤ q) : short c src := by
  have h := le64.1 h; rw [len64] at h
  obtain ⟨m, m1, m2, R⟩ := R
  exact from_tight (HcGo.MatchRun.short R (by rw [bytes_len]; exact h)) rfl

/-! ### The ways to get to the same place, as `vcgen +jp` writes them -/
theorem Sq.hdr_of (Q : Sq dst d src di an p e off lL mL) (h : ¬ d.len ≤ di) (T : Tok v mL)
    (D : (lL < 15 ∧ ∃ a, Put a d di (v ||| conv (lL <<< 4)) ∧ c = a ∧ q = di) ∨
      ¬ lL < 15 ∧ ∃ a, Put a d di (v ||| 240) ∧ ∃ d1 q1 l, (((d1.data.size : Int) = dst.data.size ∧ literalRun d1 src q1 an lL mL l) ∧ ¬ (255 ≤ l ∧ q1 < d1.len)) ∧
        ¬ d1.len ≤ q1 ∧ ∃ a, Put a d1 q1 (conv l) ∧ c = a ∧ q = q1) : Hdr dst c src (q + 1) an lL mL := by
  rcases D with ⟨l, _, P, rfl, rfl⟩ | ⟨_, _, _, _, _, l, ⟨⟨z, R⟩, n⟩, r, _, P, rfl, rfl⟩
  · exact Q.few h T l P
  · exact Q.lit_last z R n r P
theorem Sq.end_of {q0 x : Int64} (Q : Sq dst d src di an p e off lL mL) (O : Offs dst o2 src q0 p e off)
    (D : (15 ≤ mL ∧ ∃ d1 q1 l, (((d1.data.size : Int) = dst.data.size ∧ lengthRun d1 src e q1 l) ∧ ¬ (255 ≤ l ∧ q1 < d1.len)) ∧ ¬ d1.len ≤ q1 ∧
        ∃ a, Put a d1 q1 (conv l) ∧ c = a ∧ q = q1 + 1 ∧ x = l) ∨ ¬ 15 ≤ mL ∧ c = o2 ∧ q = q0 ∧ x = mL) :
    valid c src 0 q e ∧ 0 ≤ q.toInt ∧ (c.data.size : Int) = dst.data.size := by
  rcases D with ⟨_, _, _, l, ⟨⟨z, R⟩, n⟩, r, _, P, rfl, rfl, _⟩ | ⟨h, rfl, rfl, _⟩
  · have V := Q.len_last z R n r P
    exact ⟨V.1, V.2, by rw [P.1]; exact z⟩
  · exact ⟨Q.small O h, O.1.1, O.1.2.2⟩
theorem Sq.copy {part tail r : Slice UInt8} (Q : Sq dst d src di an p e off lL mL) (H : Hdr dst c src q an lL mL) (h : ¬ c.len < q + lL)
    (p' : (part.data.size : Int) = (q + lL).toInt - q.toInt ∧ ∀ k : Nat, k < part.data.size → part.data[k]! = c.data[q.toInt.toNat + k]!)
    (t' : (tail.data.size : Int) = (an + lL).toInt - an.toInt ∧ ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (r' : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (a' : a.data.size = c.data.size ∧ ∀ k : Nat, a.data[k]! = if q.toInt.toNat ≤ k ∧ k < (q + lL).toInt.toNat then r.data[k - q.toInt.toNat]! else c.data[k]!) : copied a c src q an lL := by
  obtain ⟨n1, n2, _, _, _, n6⟩ := Q.nums H
  have := Q.L
  exact copied_of H.1.1 Q.a0 n6 (by omega) rfl (by omega) p'.1 t'.1 t'.2 p'.2 r' a'.2 a'.1

/-! ### The end of a turn -/
theorem turn_end {T : Option (Slice UInt16)} {U : Option (Slice UInt32)} (X : Top dst d src t u si di an) (H : si.toInt ≤ s.toInt) (hl : s.toInt < src.data.size - 12) (K : Back src an s off p lL tO m0) (F : Fwd src (p + 4) (p + m0) off e)
    (Q : Sq dst d src di an p e off lL mL) (A : Arr T U) (W : Tab T U (si.toInt + 2)) (V : valid c src 0 q e) (q0 : 0 ≤ q.toInt) :
    holds c src T U e q e ∧ e.toInt ≤ 2 * src.data.size ∧ (left src e e).toNat < (left src an si).toNat := by
  have := X.a0; have := X.le; have := X.l; have := X.z; have := Q.m4; have := Q.le; have := Q.el
  have k := K.2.1.2; have k' := K.1.1.1.1.1
  have f := F.1.1.2
  rw [show (p + m0).toInt = p.toInt + m0.toInt from add64 (by omega) (by omega)] at f
  exact ⟨holds_of A (W.mono (by omega)) V q0 (Int.le_refl _), by omega, left_less X.a0 (by omega) (by omega) (by omega) (.inr ⟨by omega, by omega, by omega⟩)⟩
theorem last_put {T T' : Option (Slice UInt16)} {U U' : Option (Slice UInt32)} (H : holds c src T U e q e) (A : Arr T U) (e2 : (e - 2).toInt ≤ e.toInt) (P : Stored T U (e - 2) T' U') : holds c src T' U' e q e := by
  obtain ⟨v, v1, v2, v3⟩ := valid_of H
  exact holds_of P.1 (P.2 _ e2 (holds_tab A H)) v v1 v3
theorem two_before (Q : Sq dst d src di an p e off lL mL) (S : (src.len - 14).toInt = src.data.size - 14) (h : ¬ src.len - 14 ≤ e) :
    0 ≤ (e - 2).toInt ∧ (e - 2).toInt = e.toInt - 2 ∧ (e - 2 + 8).toInt = e.toInt + 6 ∧ e.toInt + 6 ≤ src.data.size := by
  have h := mt le64.2 h; rw [S] at h
  have := Q.m4; have := Q.le; have := Q.a0; have := Q.z
  have e1 : (e - 2).toInt = e.toInt - 2 := by rw [sub64, num2] <;> rw [num2] <;> omega
  exact ⟨by omega, e1, by rw [add64, e1, num8] <;> (try rw [e1, num8]) <;> omega, by omega⟩
end
end internal.lz4block
