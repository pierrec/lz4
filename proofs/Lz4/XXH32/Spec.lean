import Lz4.TCB.Frame
import Lz4.TCB.XXH32
import Lz4.Mem
/-! # xxHash-32 of bytes in memory, a stripe, a word or a byte at a time -/
namespace Lz4.XXH32
open Fmt.XXH32 VG

theorem succ_at (a : Addr) (i : Nat) : a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i := by
  rw [BitVec.add_assoc]; congr 1; rw [Nat.add_comm, BitVec.ofNat_add]; rfl
theorem bytes_cons (m : Mem) (a : Addr) (n : Nat) : bytes m a (n + 1) = m a :: bytes m (a + 1) n := by
  simp only [bytes, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · exact List.map_congr_left fun i _ => congrArg m (succ_at a i)
theorem bytes_0 (m : Mem) (a : Addr) : bytes m a 0 = [] := rfl
theorem word_read (m : Mem) (a : Addr) : m.readW a 32 = word (bytes m a 4) := by
  simp only [bytes_cons, bytes_0, Mem.readW, Mem.read, word, List.foldr]
  ext i hi
  rw [BitVec.getElem_setWidth]
  simp only [BitVec.getLsbD_append]
  rcases Nat.lt_or_ge i 8 with h | h
  · simp [h]
  rcases Nat.lt_or_ge i 16 with h | h
  · simp [show ¬ i < 8 by omega, show i - 8 < 8 by omega, BitVec.getLsbD_of_ge (m a) i (by omega)]
  rcases Nat.lt_or_ge i 24 with h | h
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, BitVec.getLsbD_of_ge (m a) i (by omega),
      BitVec.getLsbD_of_ge (m (a + 1#64)) (i - 8) (by omega)]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega, BitVec.getLsbD_of_ge (m a) i (by omega),
      BitVec.getLsbD_of_ge (m (a + 1#64)) (i - 8) (by omega), BitVec.getLsbD_of_ge (m (a + 1#64 + 1#64)) (i - 8 - 8) (by omega)]
theorem word_byte (x : BitVec 8) : word [x] = x.setWidth 32 := by simp [word]

/-- `v` after the stripe at `p`. -/
def step (m : Mem) (p : Addr) (v : Lanes) : Lanes :=
  ⟨round v.v1 (m.readW p 32), round v.v2 (m.readW (p + 4) 32), round v.v3 (m.readW (p + 8) 32), round v.v4 (m.readW (p + 12) 32)⟩
theorem stripes_short {s : List (BitVec 8)} (h : s.length < 16) (f : Nat) (v : Lanes) : stripes f v s = (v, s) := by
  unfold stripes; split
  · simp only [List.length_cons] at h; omega
  · rfl
theorem stripes_fuel : ∀ {f g : Nat} {v : Lanes} {s : List (BitVec 8)}, s.length ≤ 16 * f + 15 → s.length ≤ 16 * g + 15 → stripes f v s = stripes g v s := by
  intro f
  induction f with
  | zero => intro g v s h _; rw [stripes_short (by omega), stripes_short (by omega)]
  | succ f ih =>
    intro g v s h h'
    by_cases c : s.length < 16
    · rw [stripes_short c, stripes_short c]
    · cases g with
      | zero => omega
      | succ g =>
        match s, c with
        | a0 :: a1 :: a2 :: a3 :: b0 :: b1 :: b2 :: b3 :: c0 :: c1 :: c2 :: c3 :: d0 :: d1 :: d2 :: d3 :: s, _ =>
          simp only [List.length_cons] at h h'
          simp only [stripes]; exact ih (by omega) (by omega)
        | [], c | [_], c | [_, _], c | [_, _, _], c | [_, _, _, _], c | [_, _, _, _, _], c | [_, _, _, _, _, _], c | [_, _, _, _, _, _, _], c
        | [_, _, _, _, _, _, _, _], c | [_, _, _, _, _, _, _, _, _], c | [_, _, _, _, _, _, _, _, _, _], c | [_, _, _, _, _, _, _, _, _, _, _], c
        | [_, _, _, _, _, _, _, _, _, _, _, _], c | [_, _, _, _, _, _, _, _, _, _, _, _, _], c | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], c
        | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], c => simp at c
/-- `v` after all stripes of the `n` bytes at `p`. -/
def lanes (m : Mem) (p : Addr) (n : Nat) (v : Lanes) : Lanes := (stripes n v (bytes m p n)).1
theorem bytes_16 (m : Mem) (p : Addr) (n : Nat) : bytes m p (n + 16) = bytes m p 4 ++ bytes m (p + 4) 4 ++ bytes m (p + 8) 4 ++ bytes m (p + 12) 4 ++ bytes m (p + 16) n := by
  simp only [bytes_cons, BitVec.add_assoc]; rfl
theorem stripes_step {m : Mem} {p : Addr} {n : Nat} (f : Nat) (v : Lanes) : stripes (f + 1) v (bytes m p (n + 16)) = stripes f (step m p v) (bytes m (p + 16) n) := by
  simp only [step, word_read, bytes_16]
  simp only [bytes_cons]; rfl
theorem stripes_mem (m : Mem) : ∀ (n : Nat) (p : Addr) (v : Lanes),
    stripes n v (bytes m p n) = (lanes m p n v, bytes m (p + BitVec.ofNat 64 (n / 16 * 16)) (n % 16)) := by
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  intro p v
  by_cases c : n < 16
  · unfold lanes
    rw [stripes_short (by rw [bytes_length]; exact c), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
    have e : stripes (k + 16) v (bytes m p (k + 16)) = stripes k (step m p v) (bytes m (p + 16) k) := by
      rw [show k + 16 = (k + 15) + 1 from rfl, stripes_step]; exact stripes_fuel (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)
    unfold lanes; rw [e, ih k (by omega)]
    congr 2
    · rw [show (k + 16) / 16 * 16 = 16 + k / 16 * 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    · omega
theorem lanes_short {m : Mem} {p : Addr} {n : Nat} (h : n < 16) (v : Lanes) : lanes m p n v = v := by unfold lanes; rw [stripes_short (by rw [bytes_length]; exact h)]
theorem lanes_step (m : Mem) (p : Addr) (n : Nat) (v : Lanes) : lanes m p (n + 16) v = lanes m (p + 16) n (step m p v) := by
  unfold lanes
  rw [show n + 16 = (n + 15) + 1 from rfl, stripes_step, stripes_fuel (g := n) (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)]

theorem tail_4 (m : Mem) (p : Addr) (n : Nat) (h : BitVec 32) :
    tail h (bytes m p (n + 4)) = tail ((h + m.readW p 32 * p3).rotateLeft 17 * p4) (bytes m (p + 4) n) := by
  rw [word_read]; simp only [bytes_cons, BitVec.add_assoc]; rfl
theorem tail_1 {m : Mem} {p : Addr} {n : Nat} (l : n < 3) (h : BitVec 32) :
    tail h (bytes m p (n + 1)) = tail ((h + (m p).setWidth 32 * p5).rotateLeft 11 * p1) (bytes m (p + 1) n) := by
  rw [← word_byte]
  match n, l with
  | 0, _ => simp only [bytes_cons, bytes_0, tail]
  | 1, _ => simp only [bytes_cons, bytes_0, tail]
  | 2, _ => simp only [bytes_cons, bytes_0, tail]
theorem tail_0 (m : Mem) (p : Addr) (h : BitVec 32) : tail h (bytes m p 0) = h := rfl

/-- The hash, from what the two loops leave. -/
theorem hash_long {m : Mem} {p : Addr} {n : Nat} (h : 16 ≤ n) :
    Fmt.xxh32 (bytes m p n) = (avalanche (tail (merge (lanes m p n start) + BitVec.ofNat 32 n) (bytes m (p + BitVec.ofNat 64 (n / 16 * 16)) (n % 16)))).toNat := by
  unfold Fmt.xxh32; rw [bytes_length, ite_eq_right (by omega), stripes_mem]
theorem hash_short {m : Mem} {p : Addr} {n : Nat} (h : n < 16) : Fmt.xxh32 (bytes m p n) = (avalanche (tail (p5 + BitVec.ofNat 32 n) (bytes m p n))).toNat := by
  unfold Fmt.xxh32; rw [bytes_length, ite_eq_left h]

/-! ### `update` -/
theorem stripes_buf (m : Mem) (b : Addr) (f : Nat) (v : Lanes) (s : List (BitVec 8)) : stripes (f + 1) v (bytes m b 16 ++ s) = stripes f (step m b v) s := by
  simp only [step, word_read, show bytes m b 16 = _ from bytes_16 m b 0, bytes_0, List.append_nil]
  simp only [bytes_cons]; rfl
theorem update_buf (m : Mem) (b p : Addr) (n : Nat) (v : Lanes) :
    (stripes (bytes m b 16 ++ bytes m p n).length v (bytes m b 16 ++ bytes m p n)).1 = lanes m p n (step m b v) := by
  rw [List.length_append, bytes_length, bytes_length, show 16 + n = (n + 15) + 1 by omega, stripes_buf]
  unfold lanes; rw [stripes_fuel (g := n) (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)]
theorem update_nil (m : Mem) (b p : Addr) (n : Nat) (v : Lanes) :
    (stripes (bytes m b 0 ++ bytes m p n).length v (bytes m b 0 ++ bytes m p n)).1 = lanes m p n v := by
  rw [bytes_0, List.nil_append, bytes_length]; rfl

/-! ### Reading and writing -/
/-- All of the `n` bytes at `p` may be read. -/
def Rd (rs : List Region) (p : Addr) (n : Nat) : Prop := ∀ k w, k + w ≤ n → InRegions rs (p + BitVec.ofNat 64 k) w
theorem Rd.of {rs : List Region} {p : Addr} {n : Nat} (h : ⟨p, n⟩ ∈ rs) (l : n < 2 ^ 64) : Rd rs p n := fun k w kw =>
  ⟨_, h, by unfold Region.Contains; rw [show p + BitVec.ofNat 64 k - p = BitVec.ofNat 64 k by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact kw⟩
theorem Rd.add {rs : List Region} {p : Addr} {n : Nat} (d : Nat) (h : Rd rs p (n + d)) : Rd rs (p + BitVec.ofNat 64 d) n := fun k w kw => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ _ (by omega)
theorem Rd.zero {rs : List Region} {p : Addr} {n : Nat} (h : Rd rs p n) {w : Nat} (l : w ≤ n) : InRegions rs p w := by
  have := h 0 w (by omega); rwa [BitVec.add_zero] at this

theorem w32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp
theorem low4 (x : BitVec 64) : x &&& 15 = BitVec.ofNat 64 (x.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem high (x : BitVec 64) : x &&& (-16) = BitVec.ofNat 64 (x.toNat / 16 * 16) := by
  have e : x &&& (-16) = x - (x &&& 15) := by
    have h : (x &&& (-16)) + (x &&& 15) = x := by
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · rw [← BitVec.and_or_distrib_left, show (-16 : BitVec 64) ||| 15 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
      · rw [BitVec.and_assoc, ← BitVec.and_assoc (-16), BitVec.and_comm (-16), BitVec.and_assoc x (-16), show (-16 : BitVec 64) &&& 15 = 0 by decide]; simp
    bv_omega
  rw [e, low4]; bv_omega

theorem write_at (m : Mem) (a : Addr) (x : BitVec 32) (y : Addr) :
    m.writeW a x y = if (y - a).toNat < 4 then x.extractLsb' (8 * (y - a).toNat) 8 else m y := by
  simp only [Mem.writeW, Mem.write, show 32 / 8 = 4 from rfl, BitVec.setWidth_eq]
theorem word_of (x : BitVec 32) : word [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8] = x := by
  simp only [word, List.foldr]; ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rcases Nat.lt_or_ge i 8 with h | h
  · simp [h, hi]
  rcases Nat.lt_or_ge i 16 with h' | h'
  · simp [hi, show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  rcases Nat.lt_or_ge i 24 with h'' | h''
  · simp [hi, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [hi, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
theorem read_same (m : Mem) (a : Addr) (x : BitVec 32) : (m.writeW a x).readW a 32 = x := by
  rw [word_read]; simp only [bytes_cons, bytes_0, write_at]
  rw [show (a - a).toNat = 0 by bv_omega, show (a + 1 - a).toNat = 1 by bv_omega, show (a + 1 + 1 - a).toNat = 2 by bv_omega, show (a + 1 + 1 + 1 - a).toNat = 3 by bv_omega]
  exact word_of x
/-- A write `d` bytes away, where `d` is 4 or more either way. -/
theorem read_other (m : Mem) {a b : Addr} (x : BitVec 32) (h : 4 ≤ (a - b).toNat ∧ (a - b).toNat ≤ 2 ^ 64 - 4) : (m.writeW b x).readW a 32 = m.readW a 32 := by
  rw [word_read, word_read]; simp only [bytes_cons, bytes_0, write_at]
  rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]
/-- Memory after `v` is written there. -/
def putLanes (m : Mem) (a : Addr) (v : Lanes) : Mem := (((m.writeW a v.v1).writeW (a + 4) v.v2).writeW (a + 8) v.v3).writeW (a + 12) v.v4
theorem lanesAt_put (m : Mem) (a : Addr) (v : Lanes) : lanesAt (putLanes m a v) a = v := by
  unfold lanesAt putLanes
  rw [read_same, read_other _ _ (by bv_omega), read_other _ _ (by bv_omega), read_other _ _ (by bv_omega), read_same,
    read_other _ _ (by bv_omega), read_other _ _ (by bv_omega), read_same, read_other _ _ (by bv_omega), read_same]
theorem put_other (m : Mem) (a : Addr) (v : Lanes) {x : Addr} (h : ¬ Region.Contains ⟨a, 16⟩ x 1) : putLanes m a v x = m x := by
  unfold Region.Contains at h; simp only at h
  unfold putLanes; simp only [write_at]
  rw [ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_right (by bv_omega), ite_eq_right (by bv_omega)]
end Lz4.XXH32
