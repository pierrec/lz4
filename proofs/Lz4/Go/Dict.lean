import Lz4.Go.Block
import Lz4.Go.DictBridge
import Lz4.Go.HCEncode
import Lz4.Go.Match
/-! # `Compressor.CompressBlockWithDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len bytes_set)
open Fmt (b nib ext encSeq)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

/-! ### The table of `src` -/
theorem nat_of {x : Int64} (h : 0 ≤ x.toInt) : (x.toBitVec.toNat : Int) = x.toInt := by
  have e : x.toInt = x.toBitVec.toInt := rfl
  have := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond] at e; split at e <;> omega
theorem and_low {x : Int64} (h : 0 ≤ x.toInt) : (x &&& 65535).toInt = x.toInt % 65536 := by
  have e : (x &&& 65535).toBitVec.toNat = x.toBitVec.toNat % 65536 := by
    show (x.toBitVec &&& 65535#64).toNat = _
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  show (x &&& 65535).toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond, e, ← nat_of h]; split <;> omega
theorem and_high {x : Int64} (h : 0 ≤ x.toInt) : (x &&& ~~~65535).toInt = x.toInt - x.toInt % 65536 := by
  have s : (x &&& ~~~65535) = x - (x &&& 65535) := by
    apply Int64.toBitVec_inj.1
    show (x.toBitVec &&& ~~~65535#64) = x.toBitVec - (x.toBitVec &&& 65535#64)
    refine BitVec.eq_sub_iff_add_eq.2 ?_
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ (by ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]; cases x.toBitVec[i] <;> cases (65535#64)[i] <;> rfl)]
    ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases x.toBitVec[i] <;> cases (65535#64)[i] <;> rfl
  have := x.toInt_lt
  rw [s, sub64, and_low h] <;> rw [and_low h] <;> omega
section
variable {e si : Int64} {v : UInt16}
theorem get_sum (e0 : 0 ≤ e.toInt ∧ e.toInt < 65536) (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) :
    (e + (si &&& ~~~65535)).toInt = e.toInt + (si.toInt - si.toInt % 65536) := by
  have m := and_high h
  rw [add64, m] <;> rw [m] <;> omega
theorem get_far (e0 : 0 ≤ e.toInt ∧ e.toInt < 65536) (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) (l : si ≤ e + (si &&& ~~~65535)) :
    (e + (si &&& ~~~65535) - 65536).toInt < si.toInt ∧ si.toInt - 65536 ≤ (e + (si &&& ~~~65535) - 65536).toInt := by
  have a := get_sum e0 h h'
  have c : (65536 : Int64).toInt = 65536 := rfl
  have a' : (e + (si &&& ~~~65535) - 65536).toInt = e.toInt + (si.toInt - si.toInt % 65536) - 65536 := by rw [sub64, a, c] <;> rw [a, c] <;> omega
  rw [le64, a] at l; rw [a']; omega
theorem get_near (e0 : 0 ≤ e.toInt ∧ e.toInt < 65536) (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) (l : ¬ si ≤ e + (si &&& ~~~65535)) :
    (e + (si &&& ~~~65535)).toInt < si.toInt ∧ si.toInt - 65536 ≤ (e + (si &&& ~~~65535)).toInt := by
  have a := get_sum e0 h h'
  rw [le64, a] at l; rw [a]; omega
theorem small16 : 0 ≤ (conv v : Int64).toInt ∧ (conv v : Int64).toInt < 65536 := by rw [conv_uint16_int64]; have := v.toNat_lt; omega
theorem get_far16 (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) (l : si ≤ conv v + (si &&& ~~~65535)) :
    (conv v + (si &&& ~~~65535) - 65536).toInt < si.toInt ∧ si.toInt - 65536 ≤ (conv v + (si &&& ~~~65535) - 65536).toInt := get_far small16 h h' l
theorem get_near16 (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) (l : ¬ si ≤ conv v + (si &&& ~~~65535)) :
    (conv v + (si &&& ~~~65535)).toInt < si.toInt ∧ si.toInt - 65536 ≤ (conv v + (si &&& ~~~65535)).toInt := get_near small16 h h' l
theorem small0 : 0 ≤ (0 : Int64).toInt ∧ (0 : Int64).toInt < 65536 := by decide
end
theorem ready_ne {c : Option Compressor} (h : ready c) : ¬ c = none := h.1
theorem some_ne {α : Type} {a : α} : ¬ some a = none := Option.some_ne_none a
theorem ready_sizes {c : Compressor} (h : ready (some c)) : (c.table.data.size : Int) = 65536 ∧ (c.inUse.data.size : Int) = 2048 := by
  have a : c.table.data.size = 65536 := h.2.1
  have b : c.inUse.data.size = 2048 := h.2.2
  omega
theorem word_in {c : Compressor} (r : ready (some c)) (h : UInt32) :
    0 ≤ (conv ((h &&& 65535) / 32) : Int64).toInt ∧ (conv ((h &&& 65535) / 32) : Int64).toInt < (c.inUse.data.size : Int) := by
  have := ready_sizes r
  rw [Bridge.word]; omega
theorem index_in {c : Compressor} (r : ready (some c)) (h : UInt32) :
    0 ≤ (conv (h &&& 65535) : Int64).toInt ∧ (conv (h &&& 65535) : Int64).toInt < (c.table.data.size : Int) := by
  have := ready_sizes r
  rw [Bridge.index]; omega
theorem Compressor.get'.correct : Compressor.get'.spec := by
  intro c h si
  vcgen [Compressor.get']
  all_goals go_zeta
  all_goals (try subst_vars)
  all_goals (try cases ⟪some _ = some _⟫)
  all_goals have P := ⟪(ready _ ∧ _) ∧ _⟫
  all_goals with_reducible first
    | exact ready_ne P.1.1
    | exact some_ne
    | exact (word_in P.1.1 _).1
    | exact (word_in P.1.1 _).2
    | exact (index_in P.1.1 _).1
    | exact (index_in P.1.1 _).2
    | exact (get_far16 P.1.2 P.2 ⟪_⟫).1
    | exact (get_far16 P.1.2 P.2 ⟪_⟫).2
    | exact (get_near16 P.1.2 P.2 ⟪_⟫).1
    | exact (get_near16 P.1.2 P.2 ⟪_⟫).2
    | exact (get_far small0 P.1.2 P.2 ⟪_⟫).1
    | exact (get_far small0 P.1.2 P.2 ⟪_⟫).2
    | exact (get_near small0 P.1.2 P.2 ⟪_⟫).1
    | exact (get_near small0 P.1.2 P.2 ⟪_⟫).2
go_spec Compressor.get'.correct
theorem ready_put {c : Compressor} {a : Slice UInt16} {b : Slice UInt32} {A B : Prop} (h : ready (some c)) (ha : a.data.size = c.table.data.size ∧ A)
    (hb : b.data.size = c.inUse.data.size ∧ B) : ready (some { table := a, inUse := b, dict := c.dict, dictData := c.dictData }) :=
  ⟨Option.some_ne_none _, ha.1.trans h.2.1, hb.1.trans h.2.2⟩
theorem Compressor.put.correct : Compressor.put.spec := by
  intro c h si
  vcgen [Compressor.put]
  all_goals go_zeta
  all_goals (try subst_vars)
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals have P := ⟪ready _⟫
  all_goals (try dsimp only)
  all_goals first
    | with_reducible first
      | exact ready_ne P
      | exact some_ne
      | exact (word_in P _).1
      | exact (word_in P _).2
      | exact (index_in P _).1
      | exact (index_in P _).2
      | exact ready_put P ⟪_⟫ ⟪_⟫
    | exact ⟨rfl, rfl⟩
go_spec Compressor.put.correct

/-! ### `writeLenExt` -/
section
variable {dst d a : Slice UInt8} {di q n l : Int64}
theorem c15 : (15 : Int64).toInt = 15 := rfl
theorem c255 : (255 : Int64).toInt = 255 := rfl
theorem extended_small (h : di.toInt ≤ dst.data.size) (l : n < 15) : extended dst di n dst di := by
  have l := lt64.1 l; rw [c15] at l
  show DictGo.Wrote _ _ (ext n.toInt.toNat) _ _
  rw [show ext n.toInt.toNat = [] by rw [ext, ite_eq_left (by omega)]]
  exact DictGo.Wrote.nil (by rw [bytes_len]; exact h)
theorem extending_start (h : di.toInt ≤ dst.data.size) (l : ¬ n < 15) : extending dst di n dst di (n - 15) := by
  have l := mt lt64.2 l; rw [c15] at l
  have := n.toInt_lt
  have e : (n - 15).toInt = n.toInt - 15 := by rw [sub64, c15] <;> rw [c15] <;> omega
  exact ⟨by omega, 0, by omega, DictGo.Wrote.nil (by rw [bytes_len]; exact h)⟩
theorem extending_step (E : extending dst di n d q l) (h : 255 ≤ l) (z : (d.data.size : Int) < 281474976710624) (s : St a d q 255) : extending dst di n a (q + 1) (l - 255) := by
  obtain ⟨l0, k, e, w⟩ := E
  have h := le64.1 h; rw [c255] at h
  have := l.toInt_lt; have r := s.1
  have e1 : (l - 255).toInt = l.toInt - 255 := by rw [sub64, c255] <;> rw [c255] <;> omega
  refine ⟨by omega, k + 1, by omega, ?_⟩
  rw [one r.1 (by omega), bytes_set s.2.1 s.2.2, List.replicate_succ']
  exact w.put r.1 (by rw [bytes_len]; exact r.2) _
theorem extended_end (E : extending dst di n d q l) (h : ¬ 255 ≤ l) (z : (d.data.size : Int) < 281474976710624) (s : St a d q (conv l)) : extended dst di n a (q + 1) := by
  obtain ⟨l0, k, e, w⟩ := E
  have h := mt le64.2 h; rw [c255] at h
  have r := s.1
  show DictGo.Wrote _ _ (ext n.toInt.toNat) _ _
  rw [one r.1 (by omega), bytes_set s.2.1 s.2.2, HcGo.ext_run (k := k) (l := l.toInt.toNat) (by omega) (by omega), byte_small l0 (by omega)]
  exact w.put r.1 (by rw [bytes_len]; exact r.2) _
theorem extending_short (E : extending dst di n d q l) (d0 : 0 ≤ di.toInt) (z : (d.data.size : Int) = dst.data.size) (h : ¬ (0 ≤ q.toInt ∧ q.toInt < d.data.size)) :
    (dst.data.size : Int) < di.toInt + extLen n := by
  obtain ⟨l0, k, e, w⟩ := E
  have w := w.1; rw [List.length_replicate] at w
  show _ < di.toInt + ((ext n.toInt.toNat).length : Int)
  rw [Lz4.Enc.ext_length, ite_eq_right (by omega)]; omega
end
theorem less255 {l : Int64} (h : 255 ≤ l) : (l - 255).toInt.toNat < l.toInt.toNat := by
  have h := le64.1 h; rw [c255] at h
  have := l.toInt_lt
  have e1 : (l - 255).toInt = l.toInt - 255 := by rw [sub64, c255] <;> rw [c255] <;> omega
  omega
theorem size_eq {a d e : Slice UInt8} {q : Int64} {v : UInt8} (s : St a d q v) (h : (d.data.size : Int) = e.data.size) : (a.data.size : Int) = e.data.size := by
  rw [s.2.1]; exact h
theorem writeLenExt.correct : writeLenExt.spec := by
  intro dst di n
  have set_dst := fun (a : Slice UInt8) i v => set_may a i v ((dst.data.size : Int) < di.toInt + extLen n)
  vcgen [writeLenExt, -Slice.set_spec, set_dst]
  all_goals clear set_dst
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_prop_eq_and, eq_self, Bool.false_eq_true, false_implies, true_implies, and_true] at *)
  all_goals have P := ⟪(((_ ∧ _) ∧ _) ∧ _) ∧ _⟫
  all_goals (try have I := ⟪_ ∧ ((Slice.data (α := UInt8) _).size : Int) = _ ∧ extending _ _ _ _ _ _⟫)
  all_goals (try have I := (⟪(((Slice.data (α := UInt8) _).size : Int) = _ ∧ extending _ _ _ _ _ _) ∧ ¬ _⟫))
  all_goals (try have S := ⟪St _ _ _ _⟫)
  all_goals (try with_reducible first
    | exact extended_small P.1.1.1.2 ⟪_⟫
    | exact extending_start P.1.1.1.2 ⟪_⟫
    | exact extending_step I.2.2 ⟪_⟫ (by omega) S
    | exact extended_end I.1.2 I.2 (by omega) S
    | exact extending_short I.2.2 P.1.1.1.1 I.2.1 ⟪_⟫
    | exact extending_short I.1.2 P.1.1.1.1 I.1.1 ⟪_⟫
    | exact I.1.1 | exact I.1.2 | exact I.2 | exact I.2.1
    | exact size_eq S I.2.1 | exact size_eq S I.1.1
    | omega)
  · exact measure_down I.1 (by dsimp only; exact less255 ⟪_⟫)
  · exact I.2.2
go_spec writeLenExt.correct

/-! ### `writeSequence` -/
theorem min15 {x : Int64} (h : 0 ≤ x.toInt) : min x 15 = Int64.ofNat (nib x.toInt.toNat) ∧ nib x.toInt.toNat < 16 := by
  refine ⟨?_, by simp only [nib]; omega⟩
  apply Int64.toInt_inj.1
  have e : (Int64.ofNat (nib x.toInt.toNat)).toInt = nib x.toInt.toNat := by
    simp only [Int64.toInt_ofNat', Int64.size]; exact Int.bmod_eq_of_le (by omega) (by simp only [nib]; omega)
  rw [e]
  show (if x ≤ 15 then x else 15).toInt = _
  by_cases c : x ≤ 15
  · rw [ite_eq_left c]; have := le64.1 c; rw [c15] at this; simp only [nib]; omega
  · rw [ite_eq_right c]; have := mt le64.2 c; rw [c15] at this ⊢; simp only [nib]; omega
theorem token16 {x y : Int64} (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) : (conv (((min x 15) <<< 4) ||| (min y 15)) : UInt8).toBitVec = b (nib x.toInt.toNat * 16 + nib y.toInt.toNat) := by
  have all : ∀ i j : Fin 16, (conv (((Int64.ofNat i) <<< 4) ||| (Int64.ofNat j)) : UInt8).toBitVec = b (i * 16 + j) := by decide +kernel
  rw [(min15 hx).1, (min15 hy).1]; exact all ⟨_, (min15 hx).2⟩ ⟨_, (min15 hy).2⟩
theorem token0 {x : Int64} (hx : 0 ≤ x.toInt) : (conv ((min x 15) <<< 4) : UInt8).toBitVec = b (nib x.toInt.toNat * 16) := by
  have all : ∀ i : Fin 16, (conv ((Int64.ofNat i) <<< 4) : UInt8).toBitVec = b (i * 16) := by decide +kernel
  rw [(min15 hx).1]; exact all ⟨_, (min15 hx).2⟩
theorem offs_low {x : Int64} (h : 0 ≤ x.toInt) : (conv x : UInt8).toBitVec = b (x.toInt.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  show (conv x : UInt8).toNat = _
  rw [conv8]; simp only [b, BitVec.toNat_ofNat]; omega
theorem offs_high {x : Int64} (h : 0 ≤ x.toInt) (l : x.toInt < 65536) : (conv (x >>> 8) : UInt8).toBitVec = b (x.toInt.toNat / 256) := by
  have e : (x >>> 8).toInt = x.toInt / 256 := by
    show (x.toBitVec.sshiftRight' ((8 : Int64).toBitVec.smod 64)).toInt = _
    rw [show (8 : Int64).toBitVec.smod 64 = 8#64 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  apply BitVec.eq_of_toNat_eq
  show (conv (x >>> 8) : UInt8).toNat = _
  rw [conv8, e]; simp only [b, BitVec.toNat_ofNat]; omega
section
variable {D l : List (BitVec 8)} {n0 : Int} {d a e lit : Slice UInt8} {q L : Int64} {v : UInt8} {n : Int64} {c : Slice UInt8}
theorem wrote_put (w : DictGo.Wrote D n0 l (bytes d) q.toInt) (s : St a d q v) (h : q.toInt < 281474976710656) : DictGo.Wrote D n0 (l ++ [v.toBitVec]) (bytes a) (q + 1).toInt := by
  rw [one s.1.1 h, bytes_set s.2.1 s.2.2]; exact w.put s.1.1 (by rw [bytes_len]; exact s.1.2) _
/-- What a `copy` of all of `lit` into `d[q:q+L]` does. -/
abbrev Copy (a d lit : Slice UInt8) (q L : Int64) (n : Int64) (c : Slice UInt8) (e : Slice UInt8) : Prop :=
  ((e.data.size : Int) = (q + L).toInt - q.toInt ∧ ∀ k : Nat, k < e.data.size → e.data[k]! = d.data[q.toInt.toNat + k]!) ∧
  (c.data.size = e.data.size ∧ n.toInt = ((min e.data.size lit.data.size : Nat) : Int) ∧ ∀ k : Nat, k < e.data.size → c.data[k]! = if k < lit.data.size then lit.data[k]! else e.data[k]!) ∧
  (a.data.size = d.data.size ∧ ∀ k : Nat, a.data[k]! = if q.toInt.toNat ≤ k ∧ k < (q + L).toInt.toNat then c.data[k - q.toInt.toNat]! else d.data[k]!)
theorem wrote_copy (w : DictGo.Wrote D n0 l (bytes d) q.toInt) (q0 : 0 ≤ q.toInt) (hL : L.toInt = lit.data.size) (z : (d.data.size : Int) < 281474976710656) (z' : (lit.data.size : Int) < 281474976710656)
    (h : (q + L).toInt ≤ d.data.size) (C : Copy a d lit q L n c e) : DictGo.Wrote D n0 (l ++ bytes lit) (bytes a) (q + n).toInt ∧ (q + n).toInt = q.toInt + lit.data.size ∧ (a.data.size : Int) = d.data.size := by
  have q1 := w.2.1; rw [bytes_len] at q1
  have r : (q + L).toInt = q.toInt + lit.data.size := by rw [add64, hL] <;> omega
  obtain ⟨⟨e1, _⟩, ⟨c1, c2, c3⟩, a1, a2⟩ := C
  have r' : (q + n).toInt = q.toInt + lit.data.size := by rw [add64, c2] <;> omega
  refine ⟨?_, r', by omega⟩
  rw [r']
  refine ⟨by have := w.1; rw [List.length_append, bytes_len]; omega, by rw [bytes_len]; omega, ?_⟩
  rw [show (q.toInt + lit.data.size).toNat = q.toInt.toNat + lit.data.size by omega, bytes_piece (a := 0) (s := lit) a1 (by omega) (by omega), w.2.2, List.append_assoc]
  · rw [Lz4.Enc.piece, List.drop_zero, List.take_of_length_le (l := bytes lit) (by rw [bytes_len]; exact Nat.le_refl _)]
  · intro k
    rw [a2]
    by_cases x : q.toInt.toNat ≤ k ∧ k < (q + L).toInt.toNat
    · rw [ite_eq_left x, ite_eq_left (by omega), c3 _ (by omega), ite_eq_left (by omega), Nat.zero_add]
    · rw [ite_eq_right x, ite_eq_right (by omega)]
end
theorem within_may {α : Type} (a : Slice α) (hi : Int64) (C : Prop) : ⦃ ¬ (hi.toInt ≤ a.data.size) → C ⦄ a.within hi ⦃ fun r => hi.toInt ≤ a.data.size ∧ r = hi; GoError.onPanic C ⦄ :=
  Triple.intro fun c => (Slice.within_panics a hi _ (GoError.onPanic C)).le_wp ⟨fun h => ⟨h, rfl⟩, c⟩
section
variable {dst a d lit a2 e a3 a4 a5 r : Slice UInt8} {di q mLen offset x : Int64} {c : Slice UInt8} {m : Int64}
/-! What `writeSequence` has written after each step. -/
theorem seq_token (s : ∀ k : Nat, a.data[k]! = if k = di.toInt.toNat then conv (min lit.len 15 <<< 4 ||| min mLen 15) else dst.data[k]!) (z : a.data.size = dst.data.size)
    (h0 : 0 ≤ di.toInt) (h : di.toInt < dst.data.size) (zd : (dst.data.size : Int) < 281474976710624) (m0 : 0 ≤ mLen.toInt) :
    DictGo.Wrote (bytes dst) di.toInt [b (nib (bytes lit).length * 16 + nib mLen.toInt.toNat)] (bytes a) (di + 1).toInt ∧ (di + 1).toInt = di.toInt + 1 ∧ (a.data.size : Int) = dst.data.size ∧ lit.len.toInt = lit.data.size := by
  have L := len64 lit
  have w := wrote_put (DictGo.Wrote.nil (n := di.toInt) (by rw [bytes_len]; omega)) ⟨⟨h0, h⟩, z, s⟩ (by omega)
  rw [token16 (by omega) m0, L, Int.toNat_natCast, ← bytes_len lit] at w
  exact ⟨w, one h0 (by omega), by omega, L⟩
theorem seq_lits {l : List (BitVec 8)} (E : extended a (di + 1) lit.len d q) (w : DictGo.Wrote (bytes dst) di.toInt l (bytes a) (di + 1).toInt) (z : (d.data.size : Int) < 281474976710624) (z' : (lit.data.size : Int) < 281474976710624) (L : lit.len.toInt = lit.data.size) (h0 : 0 ≤ (di + 1).toInt) :
    DictGo.Wrote (bytes dst) di.toInt (l ++ ext (bytes lit).length) (bytes d) q.toInt ∧ q.toInt = (di + 1).toInt + (ext (bytes lit).length).length ∧ q.toInt ≤ d.data.size ∧ (q + lit.len).toInt = q.toInt + lit.data.size := by
  have E : DictGo.Wrote _ _ (ext lit.len.toInt.toNat) _ _ := E
  rw [L, Int.toNat_natCast, ← bytes_len lit] at E
  have e1 := E.1
  have e2 := E.2.1; rw [bytes_len] at e2
  exact ⟨w.trans E, e1, e2, by rw [add64, L] <;> rw [L] <;> omega⟩
theorem seq_offset {l : List (BitVec 8)} (w : DictGo.Wrote (bytes dst) di.toInt l (bytes a3) x.toInt) (zd : (a3.data.size : Int) < 281474976710624)
    (s1 : ∀ k : Nat, a4.data[k]! = if k = x.toInt.toNat then conv offset else a3.data[k]!) (z1 : a4.data.size = a3.data.size) (h0 : 0 ≤ x.toInt) (h : x.toInt < a3.data.size)
    (s2 : ∀ k : Nat, a5.data[k]! = if k = (x + 1).toInt.toNat then conv (offset >>> 8) else a4.data[k]!) (z2 : a5.data.size = a4.data.size) (h' : (x + 1).toInt < a4.data.size)
    (o1 : 1 ≤ offset.toInt) (o2 : offset.toInt < 65536) :
    DictGo.Wrote (bytes dst) di.toInt (l ++ [b (offset.toInt.toNat % 256)] ++ [b (offset.toInt.toNat / 256)]) (bytes a5) (x + 2).toInt ∧ (x + 2).toInt = x.toInt + 2 ∧ (x + 2).toInt ≤ a5.data.size ∧ (a5.data.size : Int) = a3.data.size := by
  have e1 := one h0 (by omega)
  have c2 : (2 : Int64).toInt = 2 := rfl
  have e2 : (x + 2).toInt = x.toInt + 2 := by rw [add64, c2] <;> rw [c2] <;> omega
  have w1 := wrote_put w ⟨⟨h0, h⟩, z1, s1⟩ (by omega)
  have w2 := wrote_put w1 ⟨⟨by omega, h'⟩, z2, s2⟩ (by omega)
  rw [offs_low (by omega), offs_high (by omega) o2, one (by omega) (by omega), e1, show x.toInt + 1 + 1 = (x + 2).toInt by omega] at w2
  exact ⟨w2, e2, by omega, by omega⟩
theorem seq_done (w : DictGo.Wrote (bytes dst) di.toInt ([b (nib (bytes lit).length * 16 + nib mLen.toInt.toNat)] ++ ext (bytes lit).length ++ bytes lit ++ [b (offset.toInt.toNat % 256)] ++ [b (offset.toInt.toNat / 256)]) (bytes a5) x.toInt)
    (E : extended a5 x mLen r q) : sequenced dst di lit offset mLen r q := by
  show DictGo.Wrote _ _ (encSeq _ _ _) _ _
  rw [DictGo.encSeq_pieces]; exact w.trans E
theorem seq_len : seqLen lit offset mLen = 1 + (ext (bytes lit).length).length + lit.data.size + 2 + (ext mLen.toInt.toNat).length := by
  show ((encSeq _ _ _).length : Int) = _
  rw [DictGo.encSeq_len, bytes_len]; omega
theorem lit_ext (L : lit.len.toInt = lit.data.size) : extLen lit.len = (ext (bytes lit).length).length := by
  show ((ext lit.len.toInt.toNat).length : Int) = _
  rw [L, Int.toNat_natCast, bytes_len]
theorem len_ext : extLen mLen = (ext mLen.toInt.toNat).length := rfl
end
theorem writeSequence.correct : writeSequence.spec := by
  intro dst di lit offset mLen
  have set_dst := fun (a : Slice UInt8) i v => set_may a i v ((dst.data.size : Int) < di.toInt + seqLen lit offset mLen)
  have in_dst := fun (a : Slice UInt8) i => within_may a i ((dst.data.size : Int) < di.toInt + seqLen lit offset mLen)
  vcgen [writeSequence, -Slice.set_spec, set_dst, -Slice.within_spec, in_dst]
  all_goals clear set_dst in_dst
  tidy
  all_goals (try rw [seq_len])
  all_goals (try have L := len64 lit)
  all_goals (try have LE := lit_ext L)
  all_goals (try have ME := len_ext (mLen := mLen))
  all_goals (try (have X := seq_token (dst := dst) (di := di) (lit := lit) (mLen := mLen) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; obtain ⟨W1, d1, z1, _⟩ := X))
  all_goals (try (have X := seq_lits ⟪extended _ (di + 1) lit.len _ _⟫ W1 (by omega) ⟪_⟫ L (by omega); obtain ⟨W2, d2, z2, r2⟩ := X))
  all_goals (try have H := ⟪Int64.toInt (_ + lit.len) ≤ _⟫)
  all_goals (try (have X := wrote_copy W2 (by omega) L (by omega) (by omega) H ⟨⟨⟪_⟫, ⟪_⟫⟩, ⟨⟪_⟫, ⟪_⟫, ⟪_⟫⟩, ⟪_⟫, ⟪_⟫⟩; obtain ⟨W3, d3, z3⟩ := X))
  all_goals (try (have X := seq_offset (offset := offset) W3 (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; obtain ⟨W4, d4, z4, z5⟩ := X))
  all_goals (try omega)
  · have O := ⟪¬ (0 ≤ Int64.toInt _ ∧ _)⟫
    rw [one (by omega) (by omega)] at O; omega
  · with_reducible exact seq_done W4 ⟪_⟫
go_spec writeSequence.correct

end internal.lz4block
