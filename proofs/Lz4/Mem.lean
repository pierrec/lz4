import Lz4.Contract
import Lz4.Bytes
/-! Verified Garbage's memory, by numbers. -/
namespace Lz4
open VG (Mem Addr Region InRegions)
/-! ### Reads -/
/-- A byte of a read. -/
theorem read_byte (m : Mem) (a : Addr) {n j : Nat} (hj : j < n) :
    (m.read a n).extractLsb' (8 * j) 8 = m (a + BitVec.ofNat 64 j) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    simp only [Mem.read]
    cases j with
    | zero =>
      ext i hi
      simp [BitVec.getLsbD_append, hi]
    | succ j =>
      have : a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; rw [Nat.add_comm, BitVec.ofNat_add]; rfl
      rw [this, ← ih (a + 1) (by omega)]
      ext i hi
      simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append,
        show ¬ (8 * (j + 1) + i < 8) by omega, ite_false]
      congr 1; omega

theorem read_le (m : Nat → Byte) (mem : Mem) (w : Nat) : ∀ (a : Addr) (n : Nat),
    (∀ j, j < w → m (n + j) = mem (a + BitVec.ofNat 64 j)) → (mem.read a w).toNat = le m n w := by
  induction w with
  | zero => intros; rfl
  | succ w ih =>
    intro a n h
    have h0 := h 0 (by omega)
    have := ih (a + 1) (n + 1) fun j hj => by
      rw [show n + 1 + j = n + (j + 1) by omega, h _ (by omega)]; congr 1
      rw [BitVec.add_assoc]; congr 1; rw [Nat.add_comm, BitVec.ofNat_add]; rfl
    simp only [Nat.add_zero, BitVec.add_zero] at h0
    simp only [Mem.read, le, BitVec.toNat_append, this, h0]
    have := (mem a).isLt
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt this]; omega

theorem bytes_getD {m : Mem} {a : Addr} {n i : Nat} (h : i < n) : (bytes m a n).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytes, List.getD_eq_getElem?_getD, h]

theorem bytes_length {m : Mem} {a : Addr} {n : Nat} : (bytes m a n).length = n := by simp [bytes]
/-! ### Accesses -/
theorem ofNat_at {A : Addr} {n j : Nat} (e : A.toNat = n) : A + BitVec.ofNat 64 j = BitVec.ofNat 64 (n + j) := by
  rw [BitVec.ofNat_add, ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
/-- Memory at numbers. -/
def mm (m : Mem) : Nat → Byte := fun a => m (BitVec.ofNat 64 a)
/-- A load, from memory at numbers. -/
theorem mread {m : Mem} {A : Addr} {n : Nat} (e : A.toNat = n) (w : Nat) : (m.read A w).toNat = le (mm m) n w :=
  read_le _ _ _ _ _ fun j _ => by rw [ofNat_at e]; rfl
/-- A store. -/
theorem mwrite {m : Mem} {A : Addr} {n w : Nat} (e : A.toNat = n) (hw : n + w ≤ 18446744073709551616) (u : BitVec (8 * w)) (f : Nat → Byte)
    (hf : ∀ j, j < w → f j = u.extractLsb' (8 * j) 8) {a : Nat} (ha : a < 18446744073709551616) :
    mm (m.write A w u) a = put (mm m) n w f a := by
  have q : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  simp only [mm, put, Mem.write]
  by_cases c : n ≤ a ∧ a < n + w
  · have q2 : (BitVec.ofNat 64 a - A).toNat = a - n := by bv_omega
    rw [ite_eq_left c, ite_eq_left (by omega), q2]; exact (hf _ (by omega)).symm
  · rw [ite_eq_right c, ite_eq_right (by bv_omega)]
theorem ext_of {w k : Nat} {u : BitVec (8 * w)} (e : u.toNat = k % 2 ^ (8 * w)) : ∀ j, j < w → byteOf k j = u.extractLsb' (8 * j) 8 := by
  intro j hj
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, e, byteOf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.pow_mul, show 2 ^ 8 = 256 from rfl]
  obtain ⟨d, rfl⟩ : ∃ d, w = j + (d + 1) := ⟨w - j - 1, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left ..)]

/-- A region holds `w` bytes at `n`. -/
theorem in_reg {rs : List Region} {b l : Nat} (hr : ⟨BitVec.ofNat 64 b, l⟩ ∈ rs) {A : Addr} {n w : Nat} (e : A.toNat = n) (h1 : b ≤ n) (h2 : n + w ≤ b + l)
    (h3 : b + l < 9223372036854775808) : InRegions rs A w := ⟨_, hr, by simp only [Region.Contains]; bv_omega⟩
theorem in_app {a b : List Region} {A w} (h : InRegions b A w) : InRegions (a ++ b) A w := let ⟨r, hr, c⟩ := h; ⟨r, List.mem_append_right _ hr, c⟩
theorem in_appl {a b : List Region} {A w} (h : InRegions a A w) : InRegions (a ++ b) A w := let ⟨r, hr, c⟩ := h; ⟨r, List.mem_append_left _ hr, c⟩

/-- Disjoint, at numbers. -/
theorem apart {a b : Addr} {n k : Nat} (h : Region.Disjoint ⟨a, n⟩ ⟨b, k⟩) (ha : a.toNat + n < 2 ^ 63) (hb : b.toNat + k < 2 ^ 63) {x : Nat} (h1 : a.toNat ≤ x)
    (h2 : x < a.toNat + n) (h3 : b.toNat ≤ x) (h4 : x < b.toNat + k) : False :=
  h (BitVec.ofNat 64 x) (by simp only [Region.Contains]; bv_omega) (by simp only [Region.Contains]; bv_omega)
theorem apart' {a b : Addr} {n k : Nat} (h : Region.Disjoint ⟨a, n⟩ ⟨b, k⟩) (ha : a.toNat + n < 2 ^ 63) (hb : b.toNat + k < 2 ^ 63) (hn : 0 < n) (hk : 0 < k) :
    a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat := by
  by_cases c : a.toNat ≤ b.toNat
  · by_cases d : a.toNat + n ≤ b.toNat
    · exact .inl d
    · exact (apart h ha hb c (by omega) (Nat.le_refl _) (by omega)).elim
  · by_cases d : b.toNat + k ≤ a.toNat
    · exact .inr d
    · exact (apart h ha hb (Nat.le_refl _) (by omega) (by omega) (by omega)).elim

/-! ### Words of memory, at numbers -/
theorem rw64 {m : Mem} {A : Addr} {n : Nat} (e : A.toNat = n) : (m.readW A 64).toNat = le (mm m) n 8 := by
  have r := mread (m := m) e 8; have := le_lt (mm m) n 8
  simp only [Mem.readW, BitVec.toNat_setWidth]; rw [r]; omega
theorem rw32 {m : Mem} {A : Addr} {n : Nat} (e : A.toNat = n) : (m.readW A 32).toNat = le (mm m) n 4 := by
  have r := mread (m := m) e 4; have := le_lt (mm m) n 4
  simp only [Mem.readW, BitVec.toNat_setWidth]; rw [r]; omega
theorem rw16 {m : Mem} {A : Addr} {n : Nat} (e : A.toNat = n) : (m.readW A 16).toNat = le (mm m) n 2 := by
  have r := mread (m := m) e 2; have := le_lt (mm m) n 2
  simp only [Mem.readW, BitVec.toNat_setWidth]; rw [r]; omega
theorem fp_at {v : Call} {off : Nat} (h : v.sp.toNat + v.up + off < 2 ^ 63) : (v.fp off).toNat = v.sp.toNat + v.up + off := by
  unfold Call.fp; bv_omega
theorem word_at {v : Call} {off : Nat} (h : v.sp.toNat + v.up + off < 2 ^ 63) : (v.word off).toNat = le (mm v.mem) (v.sp.toNat + v.up + off) 8 := rw64 (fp_at h)
theorem fp_eq {v : Call} {off : Nat} (h : v.sp.toNat + v.up + off < 2 ^ 63) : BitVec.ofNat 64 (v.sp.toNat + v.up + off) = v.fp off := by
  rw [← fp_at h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem mm_at (m : Mem) (a : Addr) (i : Nat) : mm m (a.toNat + i) = m (a + BitVec.ofNat 64 i) := by rw [ofNat_at rfl]; rfl
theorem mm_self (m : Mem) (x : Addr) : mm m x.toNat = m x := by simp only [mm]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
end Lz4
