import Lz4.Go.DictStep
import Lz4.Go.HCUnset
/-! # `nextGo`, which finds matches for HC where there is no assembly: the steps of its loops -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
open HcGo (entry tabs)
open Lz4.Hc (hashAt)
namespace internal.lz4block
set_option maxHeartbeats 1600000
set_option experimental.vcgen true

/-! ### The tables -/
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {hash chain hash' chain' : Slice T} {src : Slice UInt8} {p si next : Int64} {h : UInt32} {n : Nat} {v : T}
omit [Inhabited T] [DecidableEq T] in
theorem conv_entry (w : HcGo.Fits T n) (l : entry v < 2147483648) : (conv v : Int64).toInt = entry v := by
  have ⟨a, b⟩ := w.2 v
  rw [toInt_conv v (by omega)]; simp only [entry] at *; omega
omit [Inhabited T] [DecidableEq T] in
theorem entry_conv (w : HcGo.Fits T n) (z : (n : Int) ≤ 2147483647) (h0 : 0 ≤ p.toInt) (h : p.toInt < n) : entry (conv p : T) = p.toInt.toNat := by
  obtain ⟨m, hm⟩ : ∃ m : Nat, p.toInt = m := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
  show (GoInteger.toGoInt (GoInteger.ofGoInt p.toInt : T) % 4294967296).toNat = _
  rw [hm, w.1 m (by omega)]; omega
omit [DecidableEq T] in
/-- After the stores for `p`: `v` is what the entry for its hash was. -/
theorem add_pos {dl : Int} (w : HcGo.Fits T src.data.size) (z : (src.data.size : Int) ≤ 2147483647) (S : HcGo.Sound (bytes src) hash chain dl p.toInt) (l : p.toInt < src.data.size)
    (H : hashAt (bytes src) p.toInt.toNat = h.toNat) (hl : h.toNat < 65536) (ev : entry v = entry hash.data[(conv h : Int64).toInt.toNat]!)
    (cz : chain'.data.size = chain.data.size) (hc : ∀ k : Nat, chain'.data[k]! = if k = (p &&& 65535).toInt.toNat then v else chain.data[k]!)
    (hz : hash'.data.size = hash.data.size) (hh : ∀ k : Nat, hash'.data[k]! = if k = (conv h : Int64).toInt.toNat then conv p else hash.data[k]!) :
    HcGo.Sound (bytes src) hash' chain' dl (p.toInt + 1) ∧ ∃ S', (tabs hash' chain').Ok S' (p.toInt.toNat + 1) ∧ (entry v = 0 ∨ S' (entry v) ∧ entry v < p.toInt.toNat) := by
  obtain ⟨a, b, p0, D, S, o⟩ := S
  rw [conv_u32, Int.toNat_natCast] at ev hh
  rw [and_low p0] at hc
  have q : entry v = 0 ∨ S (entry v) := by rw [ev]; exact o.hash _ hl
  have e1 : ∀ i, i < 65536 → (tabs hash' chain').hash i = (((tabs hash chain).setChain p.toInt.toNat (entry v)).setHash h.toNat p.toInt.toNat).hash i := fun i _ => by
    show entry hash'.data[i]! = if i = h.toNat then p.toInt.toNat else entry hash.data[i]!
    rw [hh]; split
    · exact entry_conv w z p0 l
    · rfl
  have e2 : ∀ i, i < 65536 → (tabs hash' chain').chain i = (((tabs hash chain).setChain p.toInt.toNat (entry v)).setHash h.toNat p.toInt.toNat).chain i := fun i _ => by
    show entry chain'.data[i]! = if i = p.toInt.toNat % 65536 then entry v else entry chain.data[i]!
    rw [hc, show (p.toInt % 65536).toNat = p.toInt.toNat % 65536 by omega]; split <;> rfl
  have O := ((o.setChain (Nat.le_refl _) q).setHash (i := h.toNat) (p := p.toInt.toNat) (.inr rfl)).congr e1 e2
  refine ⟨⟨hz.trans a, cz.trans b, by omega, fun d i hi => ?_, _, by rw [show (p.toInt + 1).toNat = p.toInt.toNat + 1 by omega]; exact O⟩, _, O, q.imp id fun s => ⟨.inl s, o.lt _ s⟩⟩
  rw [e1 i hi]
  show (if i = h.toNat then p.toInt.toNat else entry hash.data[i]!) = 0 ∨ hashAt _ (if i = h.toNat then p.toInt.toNat else entry hash.data[i]!) = i
  split
  · next e => exact .inr (by rw [H, e])
  · exact D d i hi
omit [DecidableEq T] in
theorem sound_mono {dl a b : Int} (S : HcGo.Sound (bytes src) hash chain dl a) (l : a ≤ b) : HcGo.Sound (bytes src) hash chain dl b := by
  obtain ⟨x, y, z, D, S, o⟩ := S
  exact ⟨x, y, by omega, D, S, o.mono (by omega)⟩
theorem hash_in (S : sound (some t) src p) (hh : ∃ x, hashes x h) : 0 ≤ (conv h : Int64).toInt ∧ (conv h : Int64).toInt < t.hashTable.data.size := by
  obtain ⟨_, hh⟩ := hh
  have a : t.hashTable.data.size = 65536 := S.2.2.1
  have := hashes_lt hh; rw [conv_u32]; omega
theorem chain_in (S : ∃ q, sound (some t) src q) (p0 : 0 ≤ p.toInt) : 0 ≤ (p &&& 65535).toInt ∧ (p &&& 65535).toInt < t.chainTable.data.size := by
  obtain ⟨_, S⟩ := S
  have b : t.chainTable.data.size = 65536 := S.2.2.2.1
  rw [and_low p0]; omega
/-- The next candidate. -/
theorem walk_next (w : HcGo.Fits T src.data.size) (z : (src.data.size : Int) ≤ 2147483647) (l : si.toInt < src.data.size) (W : walks (some t) si next) (h : 0 < next.toInt) (h' : si.toInt - next.toInt < 65536) :
    walks (some t) si (conv t.chainTable.data[(next &&& 65535).toInt.toNat]!) := by
  obtain ⟨a, b, S, o, c⟩ := W
  have c := c.resolve_left (by omega)
  rw [and_low a, show (next.toInt % 65536).toNat = next.toInt.toNat % 65536 by omega]
  have q : entry t.chainTable.data[next.toInt.toNat % 65536]! = 0 ∨ S (entry t.chainTable.data[next.toInt.toNat % 65536]!) ∧ entry t.chainTable.data[next.toInt.toNat % 65536]! < next.toInt.toNat :=
    o.chain _ c.1 (by omega)
  have e := conv_entry (v := t.chainTable.data[next.toInt.toNat % 65536]!) w (by omega)
  show 0 ≤ (conv _ : Int64).toInt ∧ _
  rw [e]
  exact ⟨by omega, by omega, S, o, q.imp (by omega) fun ⟨x, y⟩ => ⟨by rwa [Int.toNat_natCast], by omega⟩⟩
/-- What the stores for `p` leave. -/
theorem stored {a : Slice UInt8} {x : UInt32} (w : HcGo.Fits T src.data.size) (z : (src.data.size : Int) ≤ 2147483647) (S : sound (some t) src p) (l : p.toInt + 4 ≤ src.data.size)
    (A : (a.data.size : Int) = (p + 4).toInt - p.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[p.toInt.toNat + k]!) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 4)) (H : hashes x h)
    (ev : entry v = entry t.hashTable.data[(conv h : Int64).toInt.toNat]!)
    (hc : chain'.data.size = t.chainTable.data.size ∧ ∀ k : Nat, chain'.data[k]! = if k = (p &&& 65535).toInt.toNat then v else t.chainTable.data[k]!)
    (hh : hash'.data.size = t.hashTable.data.size ∧ ∀ k : Nat, hash'.data[k]! = if k = (conv h : Int64).toInt.toNat then conv p else t.hashTable.data[k]!) :
    soundTo (some { hashTable := hash', chainTable := chain', start := t.start }) src p ∧
      ∃ S', (tabs hash' chain').Ok S' (p.toInt.toNat + 1) ∧ (entry v = 0 ∨ S' (entry v) ∧ entry v < p.toInt.toNat) := by
  obtain ⟨_, s1, s2⟩ := S
  have p0 : 0 ≤ p.toInt := s2.2.2.1
  have e : (p + 4).toInt = p.toInt + 4 := by rw [add64, num4] <;> rw [num4] <;> omega
  have A1 := A.1
  have q := hash_at (i := p.toInt.toNat) (by omega) A.2 hx H
  have r := add_pos w z s2 (by omega) q (hashes_lt H) ev hc.1 hc.2 hh.1 hh.2
  exact ⟨⟨some_ne, s1, r.1⟩, r.2⟩
/-- What an entry of `hashTable` is, when it is read as an `int` and written again. -/
theorem read_entry (w : HcGo.Fits T src.data.size) (z : (src.data.size : Int) ≤ 2147483647) (S : sound (some t) src p) (l : p.toInt < src.data.size) (H : ∃ x, hashes x h) :
    (conv t.hashTable.data[(conv h : Int64).toInt.toNat]! : Int64).toInt = entry t.hashTable.data[(conv h : Int64).toInt.toNat]! ∧
      entry (conv (conv t.hashTable.data[(conv h : Int64).toInt.toNat]! : Int64) : T) = entry t.hashTable.data[(conv h : Int64).toInt.toNat]! := by
  obtain ⟨_, H⟩ := H
  obtain ⟨_, _, _, _, p0, _, S', o⟩ := S
  have b : entry t.hashTable.data[(conv h : Int64).toInt.toNat]! < src.data.size := by
    rcases o.hash (conv h : Int64).toInt.toNat (by rw [conv_u32]; have := hashes_lt H; omega) with e | e
    · have e : entry t.hashTable.data[(conv h : Int64).toInt.toNat]! = 0 := e
      omega
    · have := o.lt _ e
      have : entry t.hashTable.data[(conv h : Int64).toInt.toNat]! < p.toInt.toNat := this
      omega
  have c := conv_entry (v := t.hashTable.data[(conv h : Int64).toInt.toNat]!) w (by omega)
  exact ⟨c, by rw [entry_conv w z (by omega) (by omega), c, Int.toNat_natCast]⟩
theorem stored_last {a : Slice UInt8} {x : UInt32} (w : HcGo.Fits T src.data.size) (z : (src.data.size : Int) ≤ 2147483647) (S : sound (some t) src next) (le : next.toInt ≤ p.toInt) (l : p.toInt + 4 ≤ src.data.size)
    (A : (a.data.size : Int) = (p + 4).toInt - p.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[p.toInt.toNat + k]!) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 4)) (H : hashes x h)
    (hc : chain'.data.size = t.chainTable.data.size ∧ ∀ k : Nat, chain'.data[k]! = if k = (p &&& 65535).toInt.toNat then conv (conv t.hashTable.data[(conv h : Int64).toInt.toNat]! : Int64) else t.chainTable.data[k]!)
    (hh : hash'.data.size = t.hashTable.data.size ∧ ∀ k : Nat, hash'.data[k]! = if k = (conv h : Int64).toInt.toNat then conv p else t.hashTable.data[k]!) :
    soundTo (some { hashTable := hash', chainTable := chain', start := t.start }) src p ∧
      walks (some { hashTable := hash', chainTable := chain', start := t.start }) p (conv t.hashTable.data[(conv h : Int64).toInt.toNat]!) := by
  have S : sound (some t) src p := ⟨S.1, S.2.1, sound_mono S.2.2 le⟩
  have p0 : 0 ≤ p.toInt := S.2.2.2.2.1
  have ⟨r1, r2⟩ := read_entry w z S (by omega) ⟨_, H⟩
  have ⟨q, S', o, c⟩ := stored w z S l A hx H r2 hc hh
  rw [r2] at c
  refine ⟨q, ?_⟩
  show 0 ≤ (conv _ : Int64).toInt ∧ _
  rw [r1]
  exact ⟨by omega, by omega, S', o, c.imp (by omega) fun ⟨x, y⟩ => ⟨by rwa [Int.toNat_natCast], by omega⟩⟩
theorem walk_in (S : soundTo (some t) src si) (p0 : 0 < p.toInt) : 0 ≤ (p &&& 65535).toInt ∧ (p &&& 65535).toInt < t.chainTable.data.size := by
  have b : t.chainTable.data.size = 65536 := S.2.2.2.1
  rw [and_low (by omega)]; omega
theorem sound_pos {t : Option (hcTables T)} (S : sound t src p) : 0 ≤ p.toInt := S.2.2.2.2.1
theorem sound_some {t : Option (hcTables T)} (S : sound t src p) : ¬ t = none := S.1
theorem sound_from (S : soundTo (some t) src si) (l : si.toInt + 1 ≤ p.toInt) : sound (some t) src p := ⟨S.1, S.2.1, sound_mono S.2.2 l⟩
theorem walked (W : walks (some t) si next) (h : 0 < next) (h' : si - next < 65536) (z : si.toInt < 2147483648) : 0 < next.toInt ∧ next.toInt < si.toInt ∧ si.toInt - next.toInt < 65536 := by
  obtain ⟨a, b, _, _, c⟩ := W
  have h := lt64.1 h; rw [i0] at h
  have h' := lt64.1 h'; rw [num64k, sub64 (by omega) (by omega)] at h'
  exact ⟨h, (c.resolve_left (by omega)).2, h'⟩
end

/-! ### Numbers -/
theorem and7 (x : Int64) : (x &&& ~~~7).toInt = x.toInt - x.toInt % 8 := by
  have s : (x &&& ~~~7) = x - (x &&& 7) := by
    apply Int64.toBitVec_inj.1
    show (x.toBitVec &&& ~~~7#64) = x.toBitVec - (x.toBitVec &&& 7#64)
    refine BitVec.eq_sub_iff_add_eq.2 ?_
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ (by ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]; cases x.toBitVec[i] <;> cases (7#64)[i] <;> rfl)]
    ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases x.toBitVec[i] <;> cases (7#64)[i] <;> rfl
  have l : (x &&& 7).toInt = x.toInt % 8 := by
    have e : (x &&& 7).toBitVec.toNat = x.toBitVec.toNat % 8 := by
      show (x.toBitVec &&& 7#64).toNat = _
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
    show (x &&& 7).toBitVec.toInt = _
    have q : x.toInt = x.toBitVec.toInt := rfl
    rw [q, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e]; have := x.toBitVec.isLt; split <;> split <;> omega
  have := x.le_toInt; have := x.toInt_lt
  rw [s, sub64, l] <;> rw [l] <;> omega
theorem TrailingZeros64_first (x : UInt64) : ⦃ x ≠ 0 ⦄ Bits.TrailingZeros64 x ⦃ fun r => (0 ≤ r.toInt ∧ r.toInt < 64) ∧ (∀ i, i < r.toInt.toNat → x.toNat.testBit i = false) ∧ x.toNat.testBit r.toInt.toNat = true ⦄ := by
  vcgen [Bits.TrailingZeros64]
  all_goals (try exact absurd ⟪x = 0⟫ ⟪_⟫)
  all_goals have h := ⟪¬ x = 0⟫
  all_goals have h' : x.toBitVec ≠ 0#64 := fun e => h (UInt64.toBitVec_inj.1 e)
  all_goals have l : x.toBitVec.ctz.toNat < 64 := BitVec.ctz_lt_iff_ne_zero.2 h'
  · rw [tz_index h]; omega
  · rw [tz_index h]
    have := (((1#64 <<< x.toBitVec.ctz.toNat) * 285870213051353865#64)).isLt
    show _ < ((64 : Nat) : Int)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · rw [tz_value h]; omega
  · rw [tz_value h]; omega
  · rename_i i hi
    rw [tz_value h, Int.toNat_natCast] at hi
    exact BitVec.getLsbD_false_of_lt_ctz hi
  · rw [tz_value h, Int.toNat_natCast]
    exact BitVec.getLsbD_true_ctz_of_ne_zero h'
section
variable {src a a' : Slice UInt8} {p si low sn longest best back off e cand ml b next mb ll : Int64} {x y : UInt64} {u v : UInt32}
/-- What holds at `si`. -/
structure Here (src : Slice UInt8) (si low sn longest : Int64) : Prop where
  z : (src.data.size : Int) ≤ 2147483647
  l0 : 0 ≤ low.toInt
  l1 : low.toInt ≤ si.toInt
  l2 : si.toInt < sn.toInt
  l3 : sn.toInt + 14 ≤ src.data.size
  l4 : 3 ≤ longest.toInt
  l5 : low.toInt + longest.toInt + 5 ≤ src.data.size
theorem Here.span (H : Here src si low sn longest) : (si - low).toInt = si.toInt - low.toInt := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  exact sub64 (by omega) (by omega)
/-- `sn - si`, rounded up to a multiple of 8. -/
theorem Here.maxLen (H : Here src si low sn longest) : ∃ k : Int, ((sn - si + 7) &&& ~~~7).toInt = 8 * k ∧ sn.toInt - si.toInt ≤ 8 * k ∧ 8 * k ≤ sn.toInt - si.toInt + 7 := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  have c : (7 : Int64).toInt = 7 := rfl
  have e : (sn - si).toInt = sn.toInt - si.toInt := sub64 (by omega) (by omega)
  have e : (sn - si + 7).toInt = sn.toInt - si.toInt + 7 := by rw [add64, e, c] <;> rw [e, c] <;> omega
  exact ⟨(sn.toInt - si.toInt + 7) / 8, by rw [and7, e]; omega, by omega, by omega⟩
/-- `end`, and the bounds of a load from there. -/
abbrev End (si low best e : Int64) : Prop := 0 ≤ e.toInt ∧ (e.toInt = 0 ∨ e.toInt ≤ best.toInt - (si - low).toInt - 3)
theorem leads_size (H : Here src si low sn longest) (C : leads src si low sn longest best back off) : 3 ≤ best.toInt ∧ best.toInt - (si.toInt - low.toInt) ≤ src.data.size - si.toInt - 5 ∧ longest.toInt ≤ best.toInt := by
  have := H.l3; have := H.l4; have := H.l5
  rcases C with ⟨_, _, rfl⟩ | C
  · omega
  · have := C.b0; have := C.b1; have := C.long; have := C.end_; omega
theorem end_max (H : Here src si low sn longest) (h3 : 3 ≤ best.toInt) (h : best.toInt ≤ src.data.size) : (best - (si - low) - 3).toInt = best.toInt - (si - low).toInt - 3 ∧ (max 0 (best - (si - low) - 3)).toInt = max 0 (best.toInt - (si - low).toInt - 3) := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  have B := H.span
  have e1 : (best - (si - low)).toInt = best.toInt - (si - low).toInt := sub64 (by omega) (by omega)
  have e2 : (best - (si - low) - 3).toInt = best.toInt - (si - low).toInt - 3 := by rw [sub64, e1, i3] <;> rw [e1, i3] <;> omega
  refine ⟨e2, ?_⟩
  rw [← e2]
  rcases Std.max_eq_or (a := (0 : Int64)) (b := best - (si - low) - 3) with m | m
  · have l : best - (si - low) - 3 ≤ max 0 (best - (si - low) - 3) := Std.right_le_max
    rw [m] at l ⊢; have := le64.1 l; rw [i0] at *; omega
  · have l : (0 : Int64) ≤ max 0 (best - (si - low) - 3) := Std.left_le_max
    rw [m] at l ⊢; have := le64.1 l; rw [i0] at *; omega
theorem end_first (H : Here src si low sn longest) : End si low longest (max 0 (longest - (si - low) - 3)) := by
  have := H.l0; have := H.l5; have E := (end_max H H.l4 (by omega)).2
  exact ⟨by omega, by omega⟩
/-- Both loads at `end` are within `src`. -/
theorem end_in (H : Here src si low sn longest) (h : best.toInt - (si.toInt - low.toInt) ≤ src.data.size - si.toInt - 5) (E : End si low best e) :
    (0 ≤ (si + e).toInt ∧ (si + e).toInt ≤ (si + e + 4).toInt ∧ (si + e + 4).toInt ≤ src.data.size) ∧ (si + e).toInt = si.toInt + e.toInt ∧ (si + e + 4).toInt = si.toInt + e.toInt + 4 := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  have B := H.span; obtain ⟨e0, e1⟩ := E
  have a : (si + e).toInt = si.toInt + e.toInt := add64 (by omega) (by omega)
  have b : (si + e + 4).toInt = si.toInt + e.toInt + 4 := by rw [add64, a, num4] <;> rw [a, num4] <;> omega
  omega
theorem end_cand (H : Here src si low sn longest) (h : best.toInt - (si.toInt - low.toInt) ≤ src.data.size - si.toInt - 5) (E : End si low best e) (c0 : 0 ≤ cand.toInt) (c1 : cand.toInt < si.toInt) :
    (0 ≤ (cand + e).toInt ∧ (cand + e).toInt ≤ (cand + e + 4).toInt ∧ (cand + e + 4).toInt ≤ src.data.size) ∧ (cand + e).toInt = cand.toInt + e.toInt ∧ (cand + e + 4).toInt = cand.toInt + e.toInt + 4 := by
  have := end_in H h E; have := H.z; have := E.1
  have a : (cand + e).toInt = cand.toInt + e.toInt := add64 (by omega) (by omega)
  have b : (cand + e + 4).toInt = cand.toInt + e.toInt + 4 := by rw [add64, a, num4] <;> rw [a, num4] <;> omega
  omega
/-- `a` is the `n` bytes that a load at `p` reads. -/
abbrev Read (src a : Slice UInt8) (p : Int64) (n : Int64) : Prop :=
  (a.data.size : Int) = (p + n).toInt - p.toInt ∧ ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[p.toInt.toNat + k]!
theorem loads_of (e1 : (si + e).toInt = si.toInt + e.toInt) (e2 : (si + e + 4).toInt = si.toInt + e.toInt + 4) (R : Read src a (si + e) 4) (h : u.toNat = Binary.valueOf false (a.data.toList.take 4)) : loadsAt src si e u := by
  intro k hk
  have z := R.1
  rw [← load_byte (n := 4) (p := (si + e).toInt.toNat) (by omega) R.2 h hk, e1]

/-! ### Comparing forwards -/
abbrev Same (src : Slice UInt8) (cand si ml ll : Int64) : Prop := ((0 ≤ ml.toInt ∧ ml.toInt ≤ ll.toInt) ∧ equal src cand si ml) ∧ (Int.tmod ml.toInt 8 = 0 ∨ differs src cand si ml)
/-- Where it ends, no more bytes are the same, or it went as far as it may. -/
abbrev Stop (src : Slice UInt8) (cand si ml ll : Int64) : Prop := Same src cand si ml ll ∧ (ll.toInt ≤ ml.toInt ∨ differs src cand si ml)
theorem same_first (H : Here src si low sn longest) (hl : ll = (sn - si + 7) &&& ~~~7) : Same src cand si 0 ll := by
  subst hl
  obtain ⟨k, k1, k2, k3⟩ := H.maxLen; have := H.l2
  exact ⟨⟨⟨Int.le_refl 0, by rw [i0]; omega⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩, .inl rfl⟩
theorem same_in (H : Here src si low sn longest) (c0 : 0 ≤ cand.toInt) (c1 : cand.toInt < si.toInt) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Same src cand si ml ll) (h : ml < ll) :
    ((0 ≤ (cand + ml).toInt ∧ (cand + ml).toInt ≤ (cand + ml + 8).toInt ∧ (cand + ml + 8).toInt ≤ src.data.size) ∧ (0 ≤ (si + ml).toInt ∧ (si + ml).toInt ≤ (si + ml + 8).toInt ∧ (si + ml + 8).toInt ≤ src.data.size)) ∧
      ((cand + ml).toInt = cand.toInt + ml.toInt ∧ (si + ml).toInt = si.toInt + ml.toInt ∧ (cand + ml + 8).toInt = cand.toInt + ml.toInt + 8 ∧ (si + ml + 8).toInt = si.toInt + ml.toInt + 8) ∧
      (ml + 8).toInt = ml.toInt + 8 ∧ (Int.tmod ml.toInt 8 = 0 → ml.toInt + 8 ≤ ll.toInt) := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  subst hl
  obtain ⟨k, k1, k2, k3⟩ := H.maxLen
  obtain ⟨⟨⟨s0, s1⟩, _⟩, _⟩ := S
  have h := lt64.1 h
  rw [Int.tmod_eq_emod_of_nonneg s0]
  have c : (8 : Int64).toInt = 8 := rfl
  have a1 : (cand + ml).toInt = cand.toInt + ml.toInt := add64 (by omega) (by omega)
  have a2 : (si + ml).toInt = si.toInt + ml.toInt := add64 (by omega) (by omega)
  have a3 : (cand + ml + 8).toInt = cand.toInt + ml.toInt + 8 := by rw [add64, a1, c] <;> rw [a1, c] <;> omega
  have a4 : (si + ml + 8).toInt = si.toInt + ml.toInt + 8 := by rw [add64, a2, c] <;> rw [a2, c] <;> omega
  have a5 : (ml + 8).toInt = ml.toInt + 8 := by rw [add64, c] <;> rw [c] <;> omega
  omega
theorem equal_more {n : Nat} {r : Int64} (E : equal src cand si ml) (m0 : 0 ≤ ml.toInt) (c0 : 0 ≤ cand.toInt) (s0 : 0 ≤ si.toInt) (e1 : (cand + ml).toInt = cand.toInt + ml.toInt)
    (e2 : (si + ml).toInt = si.toInt + ml.toInt) (e3 : r.toInt = ml.toInt + n) (n8 : n ≤ 8) (z1 : a.data.size = 8) (z2 : a'.data.size = 8)
    (A : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[(cand + ml).toInt.toNat + k]!) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 8))
    (B : ∀ k : Nat, k < a'.data.size → a'.data[k]! = src.data[(si + ml).toInt.toNat + k]!) (hy : y.toNat = Binary.valueOf false (a'.data.toList.take 8))
    (h : ∀ i, i < 8 * n → (x ^^^ y).toNat.testBit i = false) : equal src cand si r := by
  intro k hk
  by_cases c : k < ml.toInt.toNat
  · exact E k c
  · have ea := load_byte (n := 8) (k := k - ml.toInt.toNat) (by omega) A hx (by omega)
    have eb := load_byte (n := 8) (k := k - ml.toInt.toNat) (by omega) B hy (by omega)
    rw [← same_byte h (by omega), ← ea] at eb
    rw [show (cand + ml).toInt.toNat + (k - ml.toInt.toNat) = cand.toInt.toNat + k by omega, show (si + ml).toInt.toNat + (k - ml.toInt.toNat) = si.toInt.toNat + k by omega] at eb
    exact (UInt8.toNat_inj.1 eb).symm
/-- If byte `n` of the two loads is the same, so is that of `src`. -/
theorem same_at {n : Nat} (e1 : (cand + ml).toInt = cand.toInt + ml.toInt) (e2 : (si + ml).toInt = si.toInt + ml.toInt) (c0 : 0 ≤ cand.toInt) (s0 : 0 ≤ si.toInt) (m0 : 0 ≤ ml.toInt) (hn : n < 8)
    (z1 : a.data.size = 8) (z2 : a'.data.size = 8)
    (A : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[(cand + ml).toInt.toNat + k]!) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 8))
    (B : ∀ k : Nat, k < a'.data.size → a'.data[k]! = src.data[(si + ml).toInt.toNat + k]!) (hy : y.toNat = Binary.valueOf false (a'.data.toList.take 8)) :
    (src.data[cand.toInt.toNat + (ml.toInt.toNat + n)]!).toNat = x.toNat / 256 ^ n % 256 ∧ (src.data[si.toInt.toNat + (ml.toInt.toNat + n)]!).toNat = y.toNat / 256 ^ n % 256 := by
  have ea := load_byte (n := 8) (k := n) (by omega) A hx hn
  have eb := load_byte (n := 8) (k := n) (by omega) B hy hn
  rw [show (cand + ml).toInt.toNat + n = cand.toInt.toNat + (ml.toInt.toNat + n) by omega] at ea
  rw [show (si + ml).toInt.toNat + n = si.toInt.toNat + (ml.toInt.toNat + n) by omega] at eb
  exact ⟨ea, eb⟩
theorem same_next (H : Here src si low sn longest) (c0 : 0 ≤ cand.toInt) (c1 : cand.toInt < si.toInt) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Same src cand si ml ll) (h : ml < ll)
    (A : Read src a (cand + ml) 8) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 8)) (B : Read src a' (si + ml) 8) (hy : y.toNat = Binary.valueOf false (a'.data.toList.take 8))
    (q : x ^^^ y = 0) : Same src cand si (ml + 8) ll ∧ (ll.toInt - (ml + 8).toInt).toNat < (ll.toInt - ml.toInt).toNat := by
  obtain ⟨_, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := same_in H c0 c1 hl S h
  obtain ⟨⟨⟨s0, s1⟩, s3⟩, s2⟩ := S
  have A1 := A.1; have B1 := B.1
  have E := equal_more (n := 8) s3 s0 c0 (by omega) a1 a2 a5 (Nat.le_refl _) (by omega) (by omega) A.2 hx B.2 hy (fun i _ => by rw [q]; exact Nat.zero_testBit i)
  have s2 := s2.resolve_right fun d => d (E ml.toInt.toNat (by omega))
  have a6 := a6 s2
  rw [Int.tmod_eq_emod_of_nonneg s0] at s2
  exact ⟨⟨⟨⟨by omega, by omega⟩, E⟩, .inl (by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega)⟩, by omega⟩
theorem same_stop {r : Int64} (H : Here src si low sn longest) (c0 : 0 ≤ cand.toInt) (c1 : cand.toInt < si.toInt) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Same src cand si ml ll) (h : ml < ll)
    (A : Read src a (cand + ml) 8) (hx : x.toNat = Binary.valueOf false (a.data.toList.take 8)) (B : Read src a' (si + ml) 8) (hy : y.toNat = Binary.valueOf false (a'.data.toList.take 8))
    (R : (0 ≤ r.toInt ∧ r.toInt < 64) ∧ (∀ i, i < r.toInt.toNat → (x ^^^ y).toNat.testBit i = false) ∧ (x ^^^ y).toNat.testBit r.toInt.toNat = true) :
    Same src cand si (ml + r >>> 3) ll ∧ differs src cand si (ml + r >>> 3) := by
  obtain ⟨_, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := same_in H c0 c1 hl S h
  obtain ⟨⟨⟨s0, s1⟩, s3⟩, s2⟩ := S
  obtain ⟨⟨r0, r1⟩, r2, r3⟩ := R
  have := H.z; have := H.l3; have := H.l0; have := H.l1; have := lt64.1 h
  have A1 := A.1; have B1 := B.1
  have e := add_shr3 (ml := ml) s0 (by omega) r1 r0
  have E := equal_more s3 s0 c0 (by omega) a1 a2 e (by omega) (by omega) (by omega) A.2 hx B.2 hy (low_bits r2)
  have D : differs src cand si (ml + r >>> 3) := fun q => by
    obtain ⟨ea, eb⟩ := same_at (n := r.toInt.toNat / 8) a1 a2 c0 (by omega) s0 (by omega) (by omega) (by omega) A.2 hx B.2 hy
    rw [show ml.toInt.toNat + r.toInt.toNat / 8 = (ml + r >>> 3).toInt.toNat by omega] at ea eb
    rw [q, eb] at ea
    have t := congrArg (fun m => m.testBit (r.toInt.toNat % 8)) ea
    have w : ∀ m : Nat, (m / 256 ^ (r.toInt.toNat / 8) % 256).testBit (r.toInt.toNat % 8) = m.testBit r.toInt.toNat := fun m => by
      rw [show 256 ^ (r.toInt.toNat / 8) = 2 ^ (8 * (r.toInt.toNat / 8)) by rw [Nat.pow_mul], show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        decide_eq_true (show r.toInt.toNat % 8 < 8 by omega), Bool.true_and, show r.toInt.toNat % 8 + 8 * (r.toInt.toNat / 8) = r.toInt.toNat by omega]
    rw [w, w] at t
    rw [UInt64.toNat_xor, Nat.testBit_xor, t] at r3
    simp at r3
  refine ⟨⟨⟨⟨by omega, ?_⟩, E⟩, .inr D⟩, D⟩
  rcases s2 with s2 | s2
  · have := a6 s2; omega
  · have : ¬ 8 ≤ r.toInt := fun c => s2 (E ml.toInt.toNat (by omega))
    omega
/-- At least 4 bytes are the same, if the match is to be longer than `best`: either the 4 at `end` are the first, or `end` is further on. -/
theorem four (H : Here src si low sn longest) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Stop src cand si ml ll) (E : End si low best e)
    (L : loadsAt src si e u) (L' : loadsAt src cand e u) (h : best.toInt < ml.toInt + (si - low).toInt) : 4 ≤ ml.toInt := by
  subst hl
  obtain ⟨k, k1, k2, k3⟩ := H.maxLen
  have := H.l0; have := H.l1; have := H.l2; have := S.1.1.1
  refine Int.not_lt.1 fun c => ?_
  rcases E.2 with e | e
  · rcases S.2 with l | l
    · omega
    · refine l (UInt8.toNat_inj.1 ?_)
      have a : (src.data[(si.toInt + _).toNat + ml.toInt.toNat]!).toNat = _ := L ml.toInt.toNat (by omega)
      have b : (src.data[(cand.toInt + _).toNat + ml.toInt.toNat]!).toNat = _ := L' ml.toInt.toNat (by omega)
      rw [e, Int.add_zero] at a b
      exact b.trans a.symm
  · have := E.1; omega

/-! ### Backwards -/
abbrev Before (src : Slice UInt8) (cand si b l : Int64) : Prop := (0 ≤ b.toInt ∧ b.toInt ≤ l.toInt) ∧ equalBack src cand si b
theorem limit64 (H : Here src si low sn longest) : (min (si - low) cand).toInt = min (si.toInt - low.toInt) cand.toInt := by
  rw [← H.span]
  rcases Std.min_eq_or (a := si - low) (b := cand) with m | m
  · have l : min (si - low) cand ≤ cand := Std.min_le_right
    rw [m] at l ⊢; have := le64.1 l; omega
  · have l : min (si - low) cand ≤ si - low := Std.min_le_left
    rw [m] at l ⊢; have := le64.1 l; omega
theorem before_in (H : Here src si low sn longest) (c1 : cand.toInt < si.toInt) (B : Before src cand si b (min (si - low) cand)) (h : b < min (si - low) cand) :
    ((0 ≤ (si - b - 1).toInt ∧ (si - b - 1).toInt < src.data.size) ∧ (0 ≤ (cand - b - 1).toInt ∧ (cand - b - 1).toInt < src.data.size)) ∧
      (si - b - 1).toInt = si.toInt - b.toInt - 1 ∧ (cand - b - 1).toInt = cand.toInt - b.toInt - 1 ∧ (b + 1).toInt = b.toInt + 1 := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  have L := limit64 (cand := cand) H
  have h := lt64.1 h; have := B.1
  have a1 : (si - b).toInt = si.toInt - b.toInt := sub64 (by omega) (by omega)
  have a2 : (cand - b).toInt = cand.toInt - b.toInt := sub64 (by omega) (by omega)
  have a3 : (si - b - 1).toInt = si.toInt - b.toInt - 1 := by rw [sub64, a1, num1] <;> rw [a1, num1] <;> omega
  have a4 : (cand - b - 1).toInt = cand.toInt - b.toInt - 1 := by rw [sub64, a2, num1] <;> rw [a2, num1] <;> omega
  have a5 : (b + 1).toInt = b.toInt + 1 := one (by omega) (by omega)
  omega
theorem before_next (H : Here src si low sn longest) (c1 : cand.toInt < si.toInt) (B : Before src cand si b (min (si - low) cand)) (h : b < min (si - low) cand)
    (e : src.data[(si - b - 1).toInt.toNat]! = src.data[(cand - b - 1).toInt.toNat]!) :
    Before src cand si (b + 1) (min (si - low) cand) ∧ ((min (si - low) cand).toInt - (b + 1).toInt).toNat < ((min (si - low) cand).toInt - b.toInt).toNat := by
  obtain ⟨_, a1, a2, a3⟩ := before_in H c1 B h
  have h := lt64.1 h; have b1 := B.1
  have L := limit64 (cand := cand) H; have := H.l0
  refine ⟨⟨by omega, fun k hk => ?_⟩, by omega⟩
  rw [a1, a2] at e
  rw [a3]
  cases k with
  | zero => rw [Nat.add_zero, Nat.add_zero, show cand.toInt - (b.toInt + 1) = cand.toInt - b.toInt - 1 by omega, show si.toInt - (b.toInt + 1) = si.toInt - b.toInt - 1 by omega]; exact e.symm
  | succ k =>
    have := B.2 k (by omega)
    rw [show (cand.toInt - (b.toInt + 1)).toNat + (k + 1) = (cand.toInt - b.toInt).toNat + k by omega, show (si.toInt - (b.toInt + 1)).toNat + (k + 1) = (si.toInt - b.toInt).toNat + k by omega]
    exact this

/-! ### A longer match -/
theorem Here.most (H : Here src si low sn longest) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Stop src cand si ml ll) : si.toInt + ml.toInt ≤ sn.toInt + 7 := by
  subst hl
  obtain ⟨k, k1, k2, k3⟩ := H.maxLen
  have := S.1.1.1; omega
theorem adds (H : Here src si low sn longest) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Stop src cand si ml ll) (B : Before src cand si b (min (si - low) cand)) :
    (ml + b).toInt = ml.toInt + b.toInt ∧ (ml + (si - low)).toInt = ml.toInt + (si - low).toInt := by
  have := H.z; have := H.l0; have := H.l1; have := H.l3; have := S.1.1.1; have := B.1; have := H.most hl S
  have L := limit64 (cand := cand) H; have := H.span
  exact ⟨add64 (by omega) (by omega), add64 (by omega) (by omega)⟩
theorem longer (H : Here src si low sn longest) (c0 : 0 ≤ cand.toInt) (c1 : cand.toInt < si.toInt) (c2 : si.toInt - cand.toInt < 65536) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Stop src cand si ml ll) (B : Before src cand si b (min (si - low) cand))
    (l4 : 4 ≤ ml.toInt) (hb : longest.toInt ≤ best.toInt) (h : best.toInt < (ml + b).toInt) : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt (ml + b).toInt b.toInt (si - cand).toInt := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3; have := S.1.1.1; have b1 := B.1; have := H.most hl S
  have L := limit64 (cand := cand) H
  obtain ⟨e, _⟩ := adds H hl S B
  have o : (si - cand).toInt = si.toInt - cand.toInt := sub64 (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun k hk => ?_⟩
  rw [o, show si.toInt - b.toInt - (si.toInt - cand.toInt) = cand.toInt - b.toInt by omega]
  by_cases c : k < b.toInt.toNat
  · exact B.2 k c
  · have := S.1.1.2 (k - b.toInt.toNat) (by omega)
    rw [show cand.toInt.toNat + (k - b.toInt.toNat) = (cand.toInt - b.toInt).toNat + k by omega, show si.toInt.toNat + (k - b.toInt.toNat) = (si.toInt - b.toInt).toNat + k by omega] at this
    exact this

theorem leads_of (C : leads src si low sn longest best back off) (h : ¬ off = 0) : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt :=
  C.resolve_left fun e => h (Int64.toInt_inj.1 e.1)
theorem better {o' p' : Int64} (H : Here src si low sn longest) (C : leads src si low sn longest best o' p') (E : End si low best e) (L : loadsAt src si e u) (c0 : 0 < cand.toInt ∧ cand.toInt < si.toInt ∧ si.toInt - cand.toInt < 65536)
    (R : Read src a (cand + e) 4) (hv : v.toNat = Binary.valueOf false (a.data.toList.take 4)) (hu : ¬ ¬ v = u) (hl : ll = (sn - si + 7) &&& ~~~7) (S : Stop src cand si ml ll)
    (B : Before src cand si b (min (si - low) cand)) (h : ¬ ml + b ≤ best) (h1 : ¬ ml + (si - low) ≤ best) : leads src si low sn longest (ml + b) b (si - cand) ∧ End si low (ml + b) e := by
  obtain ⟨c0, c1, c2⟩ := c0
  have ⟨a1, a2⟩ := adds H hl S B
  have ⟨q1, q2, q3⟩ := leads_size H C
  have ⟨_, r1, r2⟩ := end_cand H q2 E (by omega) c1
  have L' : loadsAt src cand e u := Classical.not_not.1 hu ▸ loads_of r1 r2 R hv
  have h := mt le64.2 h; have h1 := mt le64.2 h1
  have l4 := four H hl S E L L' (by omega)
  refine ⟨.inr (longer H (by omega) c1 c2 hl S B l4 q3 (by omega)), E.1, E.2.imp id fun x => by omega⟩
theorem end_new {o' p' : Int64} (H : Here src si low sn longest) (C : leads src si low sn longest best o' p') (h : 0 < best - (si - low) - 3) : End si low best (best - (si - low) - 3) := by
  have ⟨q1, q2, q3⟩ := leads_size H C
  have := H.l0; have := H.l1; have := H.l2; have := H.l3; have := H.l5
  have e := (end_max H q1 (by rcases C with ⟨_, _, rfl⟩ | C; omega; have := C.b1; have := C.end_; omega)).1
  have h := lt64.1 h; rw [i0] at h
  exact ⟨by omega, .inr (by omega)⟩
theorem again {e' : Int64} {u' : UInt32} {o' p' : Int64} (H : Here src si low sn longest) (C : leads src si low sn longest best o' p') (E : End si low best e) (L : loadsAt src si e u)
    (D : (0 < best - (si - low) - 3 ∧ ∃ a : Slice UInt8, Read src a (si + (best - (si - low) - 3)) 4 ∧ ∃ w : UInt32, w.toNat = Binary.valueOf false (a.data.toList.take 4) ∧ e' = best - (si - low) - 3 ∧ u' = w) ∨
      ¬ 0 < best - (si - low) - 3 ∧ e' = e ∧ u' = u) : End si low best e' ∧ loadsAt src si e' u' := by
  rcases D with ⟨h, a, R, w, hw, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · have E' := end_new H C h
    have ⟨_, r1, r2⟩ := end_in H (leads_size H C).2.1 E'
    exact ⟨E', loads_of r1 r2 R hw⟩
  · exact ⟨E, L⟩
theorem read4 (R : Read src a p 4) (e : (p + 4).toInt = p.toInt + 4) : 4 ≤ a.data.size := by have := R.1; omega
theorem read8 (R : Read src a p 8) (e : (p + 8).toInt = p.toInt + 8) : 8 ≤ a.data.size := by have := R.1; omega
theorem less1 (h : 0 < b) : (b - 1).toInt.toNat < b.toInt.toNat := by
  have h := lt64.1 h; rw [i0] at h; have := b.toInt_lt
  rw [sub64, num1] <;> (try rw [num1]) <;> omega
theorem before_first (H : Here src si low sn longest) (c0 : 0 < cand.toInt) : Before src cand si 0 (min (si - low) cand) := by
  have L := limit64 (cand := cand) H; have := H.l1
  exact ⟨⟨Int.le_refl 0, by rw [i0]; omega⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
theorem goes {C C' : Prop} [Decidable C'] {B : Bool} (H : Test B C C') (t : ¬ ¬ B = true) : C ∧ C' := by
  rcases H with ⟨c, _, _, e⟩ | ⟨_, e⟩ <;> subst e
  · exact ⟨c, of_decide_eq_true (Classical.not_not.1 t)⟩
  · exact absurd (Classical.not_not.1 t) (by decide)
theorem leads_first : leads src si low sn best best 0 0 := .inl ⟨rfl, rfl, rfl⟩
theorem Here.load (H : Here src si low sn longest) (h : p.toInt ≤ si.toInt) (p0 : 0 ≤ p.toInt) : (0 ≤ p.toInt ∧ p.toInt ≤ (p + 4).toInt ∧ (p + 4).toInt ≤ src.data.size) ∧ (p + 4).toInt = p.toInt + 4 := by
  have := H.z; have := H.l2; have := H.l3
  have e : (p + 4).toInt = p.toInt + 4 := by rw [add64, num4] <;> rw [num4] <;> omega
  omega

/-! ### The list of matches -/
theorem conv_i32 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 2147483648) : (conv x : Int32).toInt = x.toInt := by
  show (Int32.ofInt x.toInt).toInt = _
  rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem snoc {s : List Lz4.Block.Byte} {l : List Lz4.Hc.Match} {m : Lz4.Hc.Match} {i j : Nat} (h : Lz4.Hc.Matches s i l j) (le : j ≤ m.pos) (o : m.Ok s) : Lz4.Hc.Matches s i (l ++ [m]) (m.pos + m.len) := by
  induction h with
  | nil => exact .cons le o .nil
  | cons a b _ ih => exact .cons a b (ih le)
/-- Where the search goes on after a match. -/
theorem goes_on (H : Here src si low sn longest) (C : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt) :
    (si - back).toInt = si.toInt - back.toInt ∧ (si - back + best).toInt = si.toInt - back.toInt + best.toInt ∧ si.toInt + 4 ≤ (si - back + best).toInt ∧ (si - back + best).toInt ≤ sn.toInt + 7 ∧ (si + 1).toInt = si.toInt + 1 := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3; have := C.b0; have := C.b1; have := C.end_; have := C.l4
  have a : (si - back).toInt = si.toInt - back.toInt := sub64 (by omega) (by omega)
  have b : (si - back + best).toInt = si.toInt - back.toInt + best.toInt := by rw [add64, a] <;> rw [a] <;> omega
  exact ⟨a, b, by omega, by omega, one (by omega) (by omega)⟩
theorem match_ok (H : Here src si low sn longest) (C : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt) :
    (HcGo.M (si.toInt - back.toInt, best.toInt, off.toInt)).Ok (bytes src) := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3; have := H.l4; have := C.b0; have := C.b1; have := C.end_; have := C.l4; have := C.o1; have := C.o2; have := C.o3; have := C.long
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_⟩ <;> (try rw [bytes_len]) <;> dsimp only [HcGo.M] at * <;> (try omega)
  apply BitVec.eq_of_toNat_eq
  have e := C.eq i hi
  rw [bytes_at, bytes_at, ← e]
  congr 2
  omega
section
variable {seqs seqs' : Slice hcSeq} {n low0 last : Int64}
theorem up_add (H : Here src si low sn longest) (C : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt) (U : upTo src seqs n low0 longest si low)
    (n0 : 0 ≤ n.toInt) (n1 : n.toInt < seqs.data.size) (n2 : (n + 1).toInt = n.toInt + 1) (z : seqs'.data.size = seqs.data.size)
    (s : ∀ k : Nat, seqs'.data[k]! = if k = n.toInt.toNat then { pos := conv (si - back), mLen := conv best, offset := conv off } else seqs.data[k]!) :
    (∀ m ∈ (seqs'.data.toList.map triple).take (n + 1).toInt.toNat, HcGo.Pos m ∧ longest.toInt.toNat < (HcGo.M m).len ∧ (HcGo.M m).pos < si.toInt.toNat + 1) ∧
      Lz4.Hc.Matches (bytes src) low0.toInt.toNat (((seqs'.data.toList.map triple).take (n + 1).toInt.toNat).map HcGo.M) (si - back + best).toInt.toNat := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3; have := H.l4; have := C.b0; have := C.b1; have := C.end_; have := C.l4; have := C.o1; have := C.o2; have := C.o3; have := C.long
  obtain ⟨g1, g2, g3, g4, _⟩ := goes_on H C
  have O := match_ok H C
  have e : (seqs'.data.toList.map triple).take (n + 1).toInt.toNat = (seqs.data.toList.map triple).take n.toInt.toNat ++ [(si.toInt - back.toInt, best.toInt, off.toInt)] := by
    rw [show (n + 1).toInt.toNat = n.toInt.toNat + 1 by omega]
    have b1 : n.toInt.toNat < seqs'.data.size := by omega
    rw [← List.take_append_getElem (by simpa using b1)]
    congr 1
    · apply List.ext_getElem
      · simp; omega
      · intro k h1 h2
        have k1 : k < n.toInt.toNat := by rw [List.length_take] at h1; omega
        have w := s k
        rw [ite_eq_right (by omega), getElem!_pos seqs'.data k (by omega), getElem!_pos seqs.data k (by omega)] at w
        simp [w]
    · have w := s n.toInt.toNat
      rw [ite_eq_left rfl, getElem!_pos seqs'.data _ b1] at w
      rw [List.getElem_map, Array.getElem_toList, w]
      show [((conv (si - back) : Int32).toInt, (conv best : Int32).toInt, (conv off : Int32).toInt)] = _
      rw [conv_i32, conv_i32, conv_i32, g1] <;> omega
  obtain ⟨u1, u2⟩ := U
  rw [e]
  refine ⟨fun m hm => ?_, ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · have := u1 m hm; exact ⟨this.1, this.2.1, by omega⟩
    · rw [List.mem_singleton.1 hm]
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only [HcGo.M]; omega, by dsimp only [HcGo.M]; omega⟩
  · rw [List.map_append]
    have := snoc u2 (by dsimp only [HcGo.M]; omega) O
    rw [show (si - back + best).toInt.toNat = (HcGo.M (si.toInt - back.toInt, best.toInt, off.toInt)).pos + (HcGo.M (si.toInt - back.toInt, best.toInt, off.toInt)).len by dsimp only [HcGo.M]; omega]
    exact this
theorem finds_more (H : Here src si low sn longest) (C : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt) (U : upTo src seqs n low0 longest si low)
    (n0 : 0 ≤ n.toInt) (n1 : n.toInt < seqs.data.size) (n2 : (n + 1).toInt = n.toInt + 1) (z : seqs'.data.size = seqs.data.size)
    (s : ∀ k : Nat, seqs'.data[k]! = if k = n.toInt.toNat then { pos := conv (si - back), mLen := conv best, offset := conv off } else seqs.data[k]!) : findsTo src seqs' (n + 1) low0 longest si := by
  obtain ⟨a, b⟩ := up_add H C U n0 n1 n2 z s
  have := (goes_on H C).2.2.1; have := H.l0; have := H.l1
  exact ⟨fun m hm => ⟨(a m hm).1, (a m hm).2.1, by have := (a m hm).2.2; omega⟩, _, b, fun _ => by omega⟩
theorem up_more (H : Here src si low sn longest) (C : HcGo.Chosen src.data si.toInt low.toInt sn.toInt longest.toInt best.toInt back.toInt off.toInt) (U : upTo src seqs n low0 longest si low)
    (n0 : 0 ≤ n.toInt) (n1 : n.toInt < seqs.data.size) (n2 : (n + 1).toInt = n.toInt + 1) (z : seqs'.data.size = seqs.data.size)
    (s : ∀ k : Nat, seqs'.data[k]! = if k = n.toInt.toNat then { pos := conv (si - back), mLen := conv best, offset := conv off } else seqs.data[k]!) (l3 : longest.toInt = 3) :
    upTo src seqs' (n + 1) low0 3 (si - back + best) (si - back + best) := by
  obtain ⟨a, b⟩ := up_add H C U n0 n1 n2 z s
  have := (goes_on H C).2.2.1; have := H.l0; have := H.l1
  exact ⟨fun m hm => ⟨(a m hm).1, by have := (a m hm).2.1; rw [l3] at this; exact this, by have := (a m hm).2.2; omega⟩, b⟩
theorem finds_none (H : Here src si low sn longest) (U : upTo src seqs n low0 longest si low) (n0 : 0 ≤ n.toInt) (n1 : n.toInt < seqs.data.size) : findsTo src seqs n low0 longest si := by
  obtain ⟨a, b⟩ := U
  have := H.l0; have := H.l1; have := H.l2
  refine ⟨fun m hm => ⟨(a m hm).1, (a m hm).2.1, by have := (a m hm).2.2; omega⟩, _, b, fun h => ?_⟩
  rw [List.length_take, List.length_map, Array.length_toList] at h; omega
theorem up_first : upTo src seqs 0 low longest si low := ⟨fun m hm => by simp [i0] at hm, by simpa [i0] using Lz4.Hc.Matches.nil⟩
theorem up_later {si' : Int64} (U : upTo src seqs n low0 longest si low) (l : si.toInt ≤ si'.toInt) : upTo src seqs n low0 longest si' low :=
  ⟨fun m hm => ⟨(U.1 m hm).1, (U.1 m hm).2.1, by have := (U.1 m hm).2.2; omega⟩, U.2⟩
end
theorem skips (H : Here src si low sn longest) : si.toInt < (si + ((1 : Int64) + (si - low) >>> 7)).toInt := by
  have := H.z; have := H.l0; have := H.l1; have := H.l2; have := H.l3
  have B := H.span
  have e2 : ((si - low) >>> 7).toInt = (si.toInt - low.toInt) / 128 := by
    show ((si - low).toBitVec.sshiftRight' ((7 : Int64).toBitVec.smod 64)).toInt = _
    rw [show (7 : Int64).toBitVec.smod 64 = 7#64 by decide, BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show (si - low).toBitVec.toInt = (si - low).toInt from rfl, B]; rfl
  have e3 : ((1 : Int64) + (si - low) >>> 7).toInt = 1 + (si.toInt - low.toInt) / 128 := by rw [add64, num1, e2] <;> rw [num1, e2] <;> omega
  rw [add64, e3] <;> (try rw [e3]) <;> omega
end
end internal.lz4block
