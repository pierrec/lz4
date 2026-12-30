import Lz4.Go.DictStep
/-! # `compressBlockCoreGo`, which is `Fast` where there is no assembly -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len bytes_set vars nums16 nums32)
open Fmt (b nib ext encSeq)
namespace internal.lz4block
set_option maxHeartbeats 400000
set_option experimental.vcgen true

/-! ### The table -/
abbrev Arr (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) : Prop := sized t u ∧ u ≠ none
/-- No entry in use is ahead of `s`. -/
def Tab (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) (s : Int) : Prop :=
  ∀ h : Nat, h < 65536 → ((u.getD default).data[h / 32]!).toNat.testBit (h % 32) = true → (((t.getD default).data[h]!).toNat : Int) ≤ s
section
variable {t t' : Option (Slice UInt16)} {u u' : Option (Slice UInt32)} {dst src : Slice UInt8} {h : UInt32} {si di an : Int64} {s s' : Int}
theorem Tab.mono (T : Tab t u s) (l : s ≤ s') : Tab t u s' := fun h a b => Int.le_trans (T h a b) l
theorem holds_tab (A : Arr t u) (H : holds dst src t u si di an) : Tab t u si.toInt := by
  intro h a b
  obtain ⟨n, H⟩ := H
  cases t with
  | none => exact absurd rfl n
  | some t => cases u with
    | none => exact absurd rfl A.2
    | some u =>
      have r : (nums16 t).getD h 0 ≤ si.toInt.toNat := H.inv.table h a (by
        show ((nums32 u).getD (h / 32) 0).testBit (h % 32) = true
        rw [Bridge.nums32_at]; exact b)
      rw [Bridge.nums16_at] at r
      have := H.si0
      show ((t.data[h]!).toNat : Int) ≤ _
      omega
theorem holds_of (A : Arr t u) (T : Tab t u si.toInt) (V : valid dst src 0 di an) (d0 : 0 ≤ di.toInt) (l : an.toInt ≤ si.toInt) : holds dst src t u si di an := by
  obtain ⟨v1, v2, v3, v4⟩ := V
  cases t with
  | none => exact absurd rfl A.1.1
  | some t => cases u with
    | none => exact absurd rfl A.2
    | some u =>
      refine ⟨A.1.1, ⟨⟨v1, ?_, ?_, ?_⟩, by omega, d0, v3, ?_, ?_, ?_⟩⟩
      · show ((bytes dst).take di.toInt.toNat).length ≤ (bytes dst).length
        rw [List.length_take]; omega
      · show an.toInt.toNat ≤ si.toInt.toNat
        omega
      · intro h a b
        have b : ((nums32 u).getD (h / 32) 0).testBit (h % 32) = true := b
        rw [Bridge.nums32_at] at b
        have r : ((t.data[h]!).toNat : Int) ≤ si.toInt := T h a b
        show (nums16 t).getD h 0 ≤ si.toInt.toNat
        rw [Bridge.nums16_at]; omega
      · show di.toInt ≤ (bytes dst).length
        rw [bytes_len]; exact v2
      · have z : t.data.size = 65536 := A.1.2.1
        simpa [vars, nums16] using z
      · intro x hx
        have hx : nums32 u = x := by simpa [vars] using hx
        rw [← hx]; simpa [nums32] using A.1.2.2 u rfl
end

/-! ### `get` and `put` -/
theorem shl_one {n : Nat} (h : n < 32) : ((1 : UInt32) <<< UInt32.ofNat n).toNat = 2 ^ n := by
  rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt h]
  show 1 <<< n % 2 ^ 32 = _
  rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
theorem bit_of {x : UInt32} {n : Nat} (n32 : n < 32) (h : ¬ x &&& (if n < 32 then (1 : UInt32) <<< UInt32.ofNat n else 0) = 0) : x.toNat.testBit n = true := by
  rw [ite_eq_left n32] at h
  refine Classical.byContradiction fun c => h ?_
  apply UInt32.toNat_inj.1
  rw [UInt32.toNat_and, shl_one n32]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit]
  by_cases e : n = i
  · subst e; simp [Bool.eq_false_iff.2 c]
  · simp [e]
section
variable {t t' : Slice UInt16} {u v u' : Slice UInt32} {h : UInt32} {e si : Int64} {s : Int}
theorem arr_ne {t : Option (Slice UInt16)} {u : Option (Slice UInt32)} (A : sized t u) : ¬ t = none := A.1
theorem slot_t {u : Option (Slice UInt32)} (A : sized (some t) u) : 0 ≤ (conv (h &&& 65535) : Int64).toInt ∧ (conv (h &&& 65535) : Int64).toInt < (t.data.size : Int) := by
  have a : t.data.size = 65536 := A.2.1
  rw [Bridge.index]; omega
theorem slot_u {t : Option (Slice UInt16)} (A : sized t (some u)) : 0 ≤ (conv ((h &&& 65535) / 32) : Int64).toInt ∧ (conv ((h &&& 65535) / 32) : Int64).toInt < (u.data.size : Int) := by
  have b : u.data.size = 2048 := A.2.2 u rfl
  rw [Bridge.word]; omega
theorem entry_le (T : Tab (some t) (some u) s) (l : s ≤ si.toInt)
    (b : ¬ u.data[(conv ((h &&& 65535) / 32) : Int64).toInt.toNat]! &&& (if ((h &&& 65535) % 32).toNat < 32 then (1 : UInt32) <<< UInt32.ofNat ((h &&& 65535) % 32).toNat else 0) = 0) :
    (conv t.data[(conv (h &&& 65535) : Int64).toInt.toNat]! : Int64).toInt ≤ si.toInt := by
  have b := bit_of (by rw [Bridge.bit]; omega) b
  rw [Bridge.bit, Bridge.word, Int.toNat_natCast] at b
  rw [Bridge.index, Int.toNat_natCast, conv_uint16_int64]
  exact Int.le_trans (T (h.toNat % 65536) (by omega) (by rw [show h.toNat % 65536 % 32 = h.toNat % 32 by omega]; exact b)) l
theorem far_or (e0 : 0 ≤ e.toInt ∧ e.toInt < 65536) (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) (l : si ≤ e + (si &&& ~~~65535)) (k : e.toInt ≤ si.toInt) :
    0 ≤ (e + (si &&& ~~~65535) - 65536).toInt ∨ (e + (si &&& ~~~65535) - 65536).toInt = si.toInt - 65536 := by
  have a := get_sum e0 h h'
  have c : (65536 : Int64).toInt = 65536 := rfl
  have a' : (e + (si &&& ~~~65535) - 65536).toInt = e.toInt + (si.toInt - si.toInt % 65536) - 65536 := by rw [sub64, a, c] <;> rw [a, c] <;> omega
  rw [le64, a] at l; rw [a']; omega
theorem near_pos (e0 : 0 ≤ e.toInt ∧ e.toInt < 65536) (h : 0 ≤ si.toInt) (h' : si.toInt < 281474976710624) : 0 ≤ (e + (si &&& ~~~65535)).toInt := by
  rw [get_sum e0 h h']; omega
theorem sized_put (A : sized (some t) (some u)) (a : t'.data.size = t.data.size) (b : u'.data.size = u.data.size) : Arr (some t') (some u') :=
  ⟨⟨some_ne, a.trans A.2.1, fun x hx => by cases hx; exact b.trans (A.2.2 u rfl)⟩, some_ne⟩
theorem tab_put (T : Tab (some t) (some u) s) (s0 : 0 ≤ si.toInt) (l : si.toInt ≤ s)
    (a : ∀ k : Nat, t'.data[k]! = if k = (conv (h &&& 65535) : Int64).toInt.toNat then conv si else t.data[k]!)
    (b : ∀ k : Nat, u'.data[k]! = if k = (conv ((h &&& 65535) / 32) : Int64).toInt.toNat then
      u.data[(conv ((h &&& 65535) / 32) : Int64).toInt.toNat]! ||| (if ((h &&& 65535) % 32).toNat < 32 then (1 : UInt32) <<< UInt32.ofNat ((h &&& 65535) % 32).toNat else 0) else u.data[k]!) :
    Tab (some t') (some u') s := by
  intro i hi x
  have x : (u'.data[i / 32]!).toNat.testBit (i % 32) = true := x
  show ((t'.data[i]!).toNat : Int) ≤ s
  rw [a, Bridge.index, Int.toNat_natCast]
  split
  · rw [Bridge.conv16]; omega
  · next ne =>
    refine T i hi ?_
    show (u.data[i / 32]!).toNat.testBit (i % 32) = true
    rw [b, Bridge.word, Int.toNat_natCast, Bridge.bit] at x
    split at x
    · next w =>
      rw [ite_eq_left (by omega), Bridge.setBit _ _ _ (by omega) (by omega), decide_eq_false (by omega), Bool.or_false] at x
      rw [w]; exact x
    · exact x
end
theorem get_go (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) (h : UInt32) (si : Int64) :
    ⦃ Arr t u ∧ 0 ≤ si.toInt ∧ si.toInt < 281474976710624 ⦄ compressBlockCoreGo_get t u h si
    ⦃ fun r => (r.toInt < si.toInt ∧ si.toInt - 65536 ≤ r.toInt) ∧ ∀ s, s ≤ si.toInt → Tab t u s → 0 ≤ r.toInt ∨ r.toInt = si.toInt - 65536 ⦄ := by
  vcgen [compressBlockCoreGo_get]
  tidy
  all_goals have A := ⟪sized _ _⟫
  all_goals have p := ⟪0 ≤ si.toInt⟫
  all_goals have q := ⟪si.toInt < 281474976710624⟫
  · assumption
  · exact (slot_u A).1
  · exact (slot_u A).2
  · exact arr_ne A
  · exact (slot_t A).1
  · exact (slot_t A).2
  · exact (get_far16 p q ⟪si ≤ _⟫).1
  · exact (get_far16 p q ⟪si ≤ _⟫).2
  · exact far_or small16 p q ⟪si ≤ _⟫ (entry_le ⟪Tab _ _ _⟫ ⟪_ ≤ si.toInt⟫ ⟪¬ _ = (0 : UInt32)⟫)
  · exact (get_near16 p q ⟪¬ si ≤ _⟫).1
  · exact (get_near16 p q ⟪¬ si ≤ _⟫).2
  · exact .inl (near_pos small16 p q)
  · exact (get_far small0 p q ⟪si ≤ _⟫).1
  · exact (get_far small0 p q ⟪si ≤ _⟫).2
  · exact far_or small0 p q ⟪si ≤ _⟫ p
  · exact (get_near small0 p q ⟪¬ si ≤ _⟫).1
  · exact (get_near small0 p q ⟪¬ si ≤ _⟫).2
  · exact .inl (near_pos small0 p q)
theorem put_go (t : Option (Slice UInt16)) (u : Option (Slice UInt32)) (h : UInt32) (si : Int64) :
    ⦃ Arr t u ∧ 0 ≤ si.toInt ⦄ compressBlockCoreGo_put t u h si
    ⦃ fun r => Arr r.1 r.2 ∧ ∀ s, si.toInt ≤ s → Tab t u s → Tab r.1 r.2 s ⦄ := by
  vcgen [compressBlockCoreGo_put]
  tidy
  all_goals (try cases ⟪some _ = some _⟫)
  all_goals have A := ⟪sized _ _⟫
  · exact arr_ne A
  · exact (slot_t A).1
  · exact (slot_t A).2
  · assumption
  · exact (slot_u A).1
  · exact (slot_u A).2
  · exact (slot_u A).1
  · exact (slot_u A).2
  · exact (sized_put A ⟪_ = Array.size _⟫ ⟪_ = Array.size (Slice.data (α := UInt32) _)⟫).1
  · exact tab_put ⟪Tab _ _ _⟫ ⟪0 ≤ si.toInt⟫ ⟪si.toInt ≤ _⟫ ⟪∀ k : Nat, (Slice.data (α := UInt16) _)[k]! = _⟫ ⟪∀ k : Nat, (Slice.data (α := UInt32) _)[k]! = _⟫
end internal.lz4block
