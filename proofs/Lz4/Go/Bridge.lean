import Go2Lean
import Lz4.Spec.Go
import Lz4.Go.Fast
/-! The Go code's values, as go2lean models them, in the terms of `Lz4/Spec/Go.lean`. -/
namespace Bridge
open Lz4.Enc Lz4.Block
open Fmt (b nib ext encLast)

/-! ### The last literals of a block -/
/-- What a store at `di` does. -/
theorem take_set {l : List Byte} {n : Nat} {v : Byte} (h : n < l.length) : (l.set n v).take (n + 1) = l.take n ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl n)]; simp [h]

/-- `d` starts with sequences up to `a`, and the start of the last one: `0xF0` and `k` times 255. `left` is still to add to its length. -/
def Run (d src : List Byte) (di anchor left : Int) : Prop := 0 ≤ di ∧ 0 ≤ anchor ∧ 0 ≤ left ∧ di ≤ d.length ∧
  ∃ enc k, Seqs src enc anchor.toNat ∧ src.length = anchor.toNat + 15 + 255 * k + left.toNat ∧ di.toNat = enc.length + 1 + k ∧
    d.take di.toNat = enc ++ b 0xF0 :: List.replicate k (b 255)

/-- `d[:n]` is a block but for the last literals, `src[a:]`. -/
def Headed (d src : List Byte) (n a : Nat) : Prop := n ≤ d.length ∧ ∃ enc, Seqs src enc a ∧ n = enc.length + 1 + (ext (src.length - a)).length ∧
  d.take n ++ src.drop a = enc ++ encLast (src.drop a) 0

variable {d src enc : List Byte} {a n : Nat}
theorem headed_small (s : Seqs src enc a) (t : d.take n = enc) (hn : n < d.length) (l : src.length - a < 15) :
    Headed (d.set n (b ((src.length - a) * 16))) src (n + 1) a := by
  have e : enc.length = n := by rw [← t, List.length_take]; omega
  refine ⟨by rw [List.length_set]; omega, enc, s, by simp [ext, l, e], ?_⟩
  rw [take_set hn, t]
  simp only [encLast, List.length_drop, nib, ext, l, ite_true, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
  rw [show min (src.length - a) 15 = src.length - a by omega]

theorem run_start (s : Seqs src enc a) (t : d.take n = enc) (hn : n < d.length) (l : 15 ≤ src.length - a) :
    Run (d.set n (b 0xF0)) src (n + 1 : Nat) a (src.length - a - 15 : Nat) := by
  have e : enc.length = n := by rw [← t, List.length_take]; omega
  refine ⟨by omega, by omega, by omega, by simp; omega, enc, 0, by simpa using s, by simp; omega, by simp; omega, ?_⟩
  rw [Int.toNat_natCast, take_set hn, t]; simp

theorem run_step {di anchor left : Int} (r : Run d src di anchor left) (hn : di < d.length) (hl : 255 ≤ left) :
    Run (d.set di.toNat (b 255)) src (di + 1) anchor (left - 255) := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2, h3⟩ := r
  refine ⟨by omega, r2, by omega, by simp; omega, enc, k + 1, s, by omega, by omega, ?_⟩
  rw [show (di + 1).toNat = di.toNat + 1 by omega, take_set (by omega), h3, List.replicate_succ']; simp

theorem run_end {di anchor left : Int} (r : Run d src di anchor left) (hn : di < d.length) (hl : left < 255) :
    Headed (d.set di.toNat (b left.toNat)) src (di.toNat + 1) anchor.toNat := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2, h3⟩ := r
  have x : ext (src.length - anchor.toNat) = List.replicate k (b 255) ++ [b left.toNat] := by
    simp only [ext, show ¬ src.length - anchor.toNat < 15 by omega, ite_false]
    rw [show (src.length - anchor.toNat - 15) / 255 = k by omega, show (src.length - anchor.toNat - 15) % 255 = left.toNat by omega]
  refine ⟨by simp; omega, enc, s, by rw [x]; simp; omega, ?_⟩
  rw [take_set (by omega), h3]
  simp only [encLast, List.length_drop, x, nib, List.append_assoc, List.cons_append, List.nil_append]
  rw [show min (src.length - anchor.toNat) 15 = 15 by omega]

/-! ### Where it gives up, `dst` is too short -/
theorem short_core (s : Seqs src enc a) (h : d.length ≤ enc.length) : d.length < bound src.length := by
  have := s.size; have := s.le; simp only [bound]; omega
theorem short_run {di anchor left : Int} (r : Run d src di anchor left) (h : d.length ≤ di) : d.length < bound src.length := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2, h3⟩ := r
  have := s.size; have := s.le; simp only [bound]; omega
theorem short_headed (r : Headed d src n a) (h : d.length < n + (src.length - a)) : d.length < bound src.length := by
  obtain ⟨_, enc, s, h1, _⟩ := r
  have := s.size; have := s.le; rw [ext_length] at h1; simp only [bound]; split at h1 <;> omega

theorem headed_block {d' : List Byte} (r : Headed d src n a) (h : d'.take (n + (src.length - a)) = d.take n ++ src.drop a) :
    Valid src (d'.take (n + (src.length - a))) := by
  obtain ⟨_, enc, s, _, h2⟩ := r
  exact ⟨enc, a, s, by rw [h, h2]⟩


/-! ### Slices and arrays -/
open Go2Lean
def bytes (s : Slice UInt8) : List (BitVec 8) := s.data.toList.map (·.toBitVec)
def nums16 (s : Slice UInt16) : List Nat := s.data.toList.map (·.toNat)
def nums32 (s : Slice UInt32) : List Nat := s.data.toList.map (·.toNat)
theorem nums16_getD (s : Slice UInt16) (h : Nat) : (nums16 s).getD h 0 = (s.data.getD h 0).toNat := by
  simp only [nums16, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases s.data[h]? <;> rfl
theorem nums32_getD (s : Slice UInt32) (h : Nat) : (nums32 s).getD h 0 = (s.data.getD h 0).toNat := by
  simp only [nums32, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases s.data[h]? <;> rfl
theorem bytes_len (s : Slice UInt8) : (bytes s).length = s.data.size := by simp [bytes]

/-- What `compressBlockChunk` works on. `inUse` may be nil. -/
def vars (dst src : Slice UInt8) (table : Option (Slice UInt16)) (inUse : Option (Slice UInt32)) : Vars :=
  ⟨bytes dst, bytes src, nums16 (table.getD default), inUse.map nums32⟩
theorem getD_at (s : Slice UInt8) (k : Nat) : (bytes s)[k]? = if k < s.data.size then some (s.data[k]!).toBitVec else none := by
  simp only [bytes, List.getElem?_map, Array.getElem?_toList]
  split
  · next h => rw [Array.getElem?_eq_getElem h, getElem!_pos s.data k h]; rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]; rfl
theorem bytes_set {s r : Slice UInt8} {i : Nat} {v : UInt8} (z : r.data.size = s.data.size) (h : ∀ k : Nat, r.data[k]! = if k = i then v else s.data[k]!) :
    bytes r = (bytes s).set i v.toBitVec := by
  apply List.ext_getElem?
  intro k
  rw [getD_at, h, z, List.getElem?_set, getD_at, bytes_len]
  by_cases c : i = k
  · subst c; simp
  · simp [c, show ¬ k = i from fun e => c e.symm]
theorem bytes_copied {d d' s : Slice UInt8} {n a : Nat} (z : d'.data.size = d.data.size) (hn : n + (s.data.size - a) ≤ d.data.size) (ha : a ≤ s.data.size)
    (h : ∀ k : Nat, d'.data[k]! = if n ≤ k ∧ k < n + (s.data.size - a) then s.data[a + k - n]! else d.data[k]!) :
    (bytes d').take (n + (s.data.size - a)) = (bytes d).take n ++ (bytes s).drop a := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_append, List.length_take, bytes_len, Nat.min_eq_left (by omega), List.getElem?_take, List.getElem?_drop,
    getD_at, getD_at, getD_at, h, z]
  by_cases c : k < n
  · simp [c, show k < n + (s.data.size - a) by omega, show ¬ n ≤ k by omega]
  · by_cases e : k < n + (s.data.size - a)
    · simp [c, e, show n ≤ k by omega, show k < d.data.size by omega, show a + (k - n) < s.data.size by omega, show a + k - n = a + (k - n) by omega]
    · simp [c, e, show ¬ a + (k - n) < s.data.size by omega]
theorem bytes_inj {a b : Slice UInt8} (h : bytes a = bytes b) : a = b := by
  cases a; cases b; congr
  exact Array.toList_inj.1 ((List.map_inj_right fun x y h => UInt8.toBitVec_inj.1 h).1 h)


/-! ### `table` and `inUse` -/
/-- A match has at least 4 bytes, so an anchor that is not 0 is 4 or more. -/
theorem four {src enc a} (h : Seqs src enc a) (h0 : 0 < a) : 4 ≤ a := by
  cases h with
  | nil => omega
  | snoc => omega

theorem conv16 (x : Int64) : (conv x : UInt16).toNat = (x.toInt % 65536).toNat := by
  have h : (conv x : UInt16) = UInt16.ofInt x.toInt := rfl
  rw [h]; simp [UInt16.ofInt, UInt16.toNat_ofNat']; omega

theorem low16 (h : UInt32) : (h &&& 65535).toNat = h.toNat % 65536 := by
  rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem index (h : UInt32) : (conv (h &&& 65535) : Int64).toInt = (h.toNat % 65536 : Nat) := by
  rw [conv_uint32_int64, low16]

theorem word (h : UInt32) : (conv ((h &&& 65535) / 32) : Int64).toInt = (h.toNat % 65536 / 32 : Nat) := by
  rw [conv_uint32_int64, UInt32.toNat_div, low16]; rfl

theorem bit (h : UInt32) : ((h &&& 65535) % 32).toNat = h.toNat % 32 := by
  rw [UInt32.toNat_mod, low16]; show h.toNat % 65536 % 32 = _; omega

theorem setBit (u : UInt32) (s j : Nat) (hs : s < 32) (hj : j < 32) :
    (u ||| ((1 : UInt32) <<< UInt32.ofNat s)).toNat.testBit j = (u.toNat.testBit j || decide (s = j)) := by
  have : ((1 : UInt32) <<< UInt32.ofNat s).toNat = 2 ^ s % 2 ^ 32 := by
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt hs]
    show 1 <<< s % 2 ^ 32 = _
    rw [Nat.one_shiftLeft]
  rw [UInt32.toNat_or, Nat.testBit_or, this, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  simp [hj]

theorem sub2 {si : Int64} (h : 4 ≤ si.toInt) : (si - 2).toInt = si.toInt - 2 := by
  have := si.toInt_lt
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)


variable {dst src : Slice UInt8} {t t' : Slice UInt16} {u : Option (Slice UInt32)} {si di anchor : Int64}
theorem ok_anchor {g : Vars} {si di anchor : Int} (H : g.Ok si di anchor) (h : 0 < anchor) : 4 ≤ anchor := by
  have := four H.inv.seqs (show 0 < anchor.toNat by omega)
  have : 4 ≤ anchor.toNat := this
  omega

/-- A store in `table` of a position that is not ahead of `si`, with the bit in `inUse` set. -/
theorem ok_put {u' : Option (Slice UInt32)} (H : (vars dst src (some t) u).Ok si.toInt di.toInt anchor.toInt) (h : Nat) (v : UInt16)
    (hv : v.toNat ≤ si.toInt.toNat) (ts : t'.data.size = t.data.size) (hp : ∀ k : Nat, t'.data[k]! = if k = h then v else t.data[k]!)
    (hu : u' = u ∨ ∃ a a', u = some a ∧ u' = some a' ∧ a'.data.size = a.data.size ∧
      ∀ i, i ≠ h → (a'.data[i / 32]!).toNat.testBit (i % 32) = true → (a.data[i / 32]!).toNat.testBit (i % 32) = true) :
    (vars dst src (some t') u').Ok si.toInt di.toInt anchor.toInt := by
  refine ⟨⟨H.inv.seqs, H.inv.fits, H.inv.anchor, fun i hi b => ?_⟩, H.si0, H.di0, H.anchor0, H.dile, ?_, ?_⟩
  · show (nums16 t').getD i 0 ≤ si.toInt.toNat
    rw [nums16_getD, show t'.data.getD i 0 = t'.data[i]! from Array.getElem!_eq_getD.symm, hp]
    split
    · exact hv
    · next ne =>
      have old : (nums16 t).getD i 0 ≤ si.toInt.toNat := H.inv.table i hi (by
        rcases hu with rfl | ⟨a, a', rfl, rfl, _, hb⟩
        · exact b
        · have b : ((nums32 a').getD (i / 32) 0).testBit (i % 32) = true := b
          show ((nums32 a).getD (i / 32) 0).testBit (i % 32) = true
          rw [nums32_getD, show a'.data.getD (i / 32) 0 = a'.data[i / 32]! from Array.getElem!_eq_getD.symm] at b
          rw [nums32_getD, show a.data.getD (i / 32) 0 = a.data[i / 32]! from Array.getElem!_eq_getD.symm]
          exact hb i ne b)
      rwa [nums16_getD, show t.data.getD i 0 = t.data[i]! from Array.getElem!_eq_getD.symm] at old
  · have := H.table
    simpa [vars, nums16, ts] using this
  · rcases hu with rfl | ⟨a, a', rfl, rfl, as, _⟩
    · exact H.inUse
    · intro x hx
      have := H.inUse (nums32 a) (by simp [vars])
      have hx : nums32 a' = x := by simpa [vars] using hx
      rw [← hx]; simpa [nums32, as] using this

/-- Nothing compressed yet, and no entry of `table` in use but zeros. -/
theorem ok_zero (ts : t.data.size = 65536) (us : ∀ a, u = some a → a.data.size = 2048)
    (h : (∀ i, i < 65536 → t.data.getD i 0 = 0) ∨ ∃ a, u = some a ∧ ∀ i : Nat, a.data.getD i 0 = 0) :
    (vars dst src (some t) u).Ok 0 0 0 := by
  refine ⟨⟨.nil, Nat.zero_le _, Nat.le_refl _, fun i hi b => ?_⟩, by decide, by decide, by decide, Int.natCast_nonneg _, ?_, ?_⟩
  · show (nums16 t).getD i 0 ≤ _
    rcases h with h | ⟨a, rfl, h⟩
    · rw [nums16_getD, h i hi]; exact Nat.zero_le _
    · have b : ((nums32 a).getD (i / 32) 0).testBit (i % 32) = true := b
      rw [nums32_getD, h] at b; simp at b
  · simpa [vars, nums16] using ts
  · intro x hx
    cases u with
    | none => simp [vars] at hx
    | some a => have hx : nums32 a = x := by simpa [vars] using hx
                rw [← hx]; simpa [nums32] using us a rfl
end Bridge
