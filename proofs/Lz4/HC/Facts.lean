import Lz4.HC.Arch
import Lz4.Go.HC
/-! What the proof of `hcNext16` and `hcNext32` is about: what a call is given, what holds between blocks, and facts about it. -/
namespace Lz4.HC
open VG (Mem Addr Region InRegions)
open Lz4.Fast (low xor64 upd low_spec le_eq)
open Lz4.Hc (Match Matches Tabs Found hashAt)

/-- `(sn - si + 7) &^ 7`, the most that the loop over 8 bytes finds. -/
def maxLen (sn si : Nat) : Nat := (sn - si + 7) / 8 * 8
/-! ### Bits -/
/-- The first byte that differs does. -/
theorem xor_diff {m : Nat → Byte} {a b : Nat} (h : le m a 8 ≠ le m b 8) :
    m (a + low (xor64 (le m a 8) (le m b 8)) / 8) ≠ m (b + low (xor64 (le m a 8) (le m b 8)) / 8) := by
  have la := le_lt m a 8; have lb := le_lt m b 8
  have hl := (Lz4.Fast.xor_bytes h).1
  have hx : xor64 (le m a 8) (le m b 8) = le m a 8 ^^^ le m b 8 := by unfold xor64; rfl
  rw [hx] at hl ⊢
  have ⟨_, hs, _⟩ := low_spec (x := le m a 8 ^^^ le m b 8)
    (fun e => h (Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) e; simpa using this)) (Nat.xor_lt_two_pow (n := 64) la lb)
  generalize low (le m a 8 ^^^ le m b 8) = l at *
  intro e
  rw [← byte_le m a hl, ← byte_le m b hl] at e
  have q := congrArg (·.getLsbD (l % 8)) e
  simp only [byteOf, BitVec.getLsbD_ofNat, show l % 8 < 8 by omega, decide_true, Bool.true_and] at q
  rw [show 256 ^ (l / 8) = 2 ^ (8 * (l / 8)) by rw [Nat.pow_mul], Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, show l % 8 + 8 * (l / 8) = l by omega] at q
  rw [Nat.testBit_xor, q] at hs; simp at hs
theorem shr32_lt (x : Nat) : shr32 x 16 < 65536 := by unfold shr32; rw [shrw'.2]; omega
theorem and8 {x : Nat} (h : x < W64) : x &&& 18446744073709551608 = x / 8 * 8 := by
  rw [show 18446744073709551608 = (2 ^ 61 - 1) <<< 3 from rfl, show x / 8 * 8 = (x >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases c : 3 ≤ i
  · by_cases d : i < 64
    · simp [c, show i - 3 < 61 by omega, show 3 + (i - 3) = i by omega]
    · rw [Nat.testBit_lt_two_pow (show x < 2 ^ i from Nat.lt_of_lt_of_le (show x < 2 ^ 64 from h) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [c, show 3 + (i - 3) = i by omega, Nat.testBit_lt_two_pow (show x < 2 ^ i from Nat.lt_of_lt_of_le (show x < 2 ^ 64 from h) (Nat.pow_le_pow_right (by decide) (by omega)))]
  · simp [c]
/-- The bytes above the last one that differs are the same. -/
theorem xor_high {m : Nat → Byte} {a b : Nat} (h : le m a 8 ≠ le m b 8) :
    high (xor64 (le m a 8) (le m b 8)) / 8 < 8 ∧ ∀ j, j < high (xor64 (le m a 8) (le m b 8)) / 8 → m (a + (7 - j)) = m (b + (7 - j)) := by
  have la := le_lt m a 8; have lb := le_lt m b 8
  have hx : xor64 (le m a 8) (le m b 8) = le m a 8 ^^^ le m b 8 := by unfold xor64; rfl
  rw [hx]
  have nz : le m a 8 ^^^ le m b 8 ≠ 0 := fun e => h (Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) e; simpa using this)
  have lt : le m a 8 ^^^ le m b 8 < 2 ^ 64 := Nat.xor_lt_two_pow (n := 64) la lb
  have e : (BitVec.ofNat 64 (le m a 8 ^^^ le m b 8)).toNat = le m a 8 ^^^ le m b 8 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt lt
  have q := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat 64 (le m a 8 ^^^ le m b 8))
  have l : (BitVec.ofNat 64 (le m a 8 ^^^ le m b 8)).clz.toNat < 64 := by
    have := BitVec.lt_def.1 (BitVec.clz_lt_iff_ne_zero.2 (fun z => nz (by rw [← e, z]; rfl) : BitVec.ofNat 64 (le m a 8 ^^^ le m b 8) ≠ 0#64)); simpa using this
  rw [e] at q
  rw [show high (le m a 8 ^^^ le m b 8) = (BitVec.ofNat 64 (le m a 8 ^^^ le m b 8)).clz.toNat by unfold high; rfl]
  generalize (BitVec.ofNat 64 (le m a 8 ^^^ le m b 8)).clz.toNat = k at *
  refine ⟨by omega, fun j hj => ?_⟩
  rw [← byte_le m a (show 7 - j < 8 by omega), ← byte_le m b (show 7 - j < 8 by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteOf, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [show 256 ^ (7 - j) = 2 ^ (8 * (7 - j)) by rw [Nat.pow_mul], Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have := Nat.testBit_lt_two_pow (i := i + 8 * (7 - j)) (Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (by decide) (by omega)))
  simpa using this
/-! ### The tables -/
/-- `Tabs.Ok`, and `Tabs.Hashed` if the tables were before the call. -/
structure In (was : Prop) (src : List Byte) (t : Tabs) (S : Nat → Prop) (a : Nat) : Prop where
  ok : t.Ok S a
  hashed : was → t.Hashed src
theorem In.mono {was src t S a b} (h : In was src t S a) (hab : a ≤ b) : In was src t S b := ⟨h.ok.mono hab, h.hashed⟩
/-- Adding position `p`. -/
theorem add_ok {was : Prop} {src : List Byte} {t u : Nat → Nat} {S a h p M} (o : In was src ⟨t, u⟩ S a) (hp : a ≤ p) (hh : h < 65536) (hs : hashAt src p = h) (hM : p < M) :
    In was src ⟨upd t h (p % M), upd u (p % 65536) (t h % M)⟩ (fun q => S q ∨ q = p) (p + 1) := by
  have v := o.ok.hash h hh
  have e : t h % M = t h := Nat.mod_eq_of_lt (by rcases v with v | v
                                                 · dsimp only at v; omega
                                                 · have := o.ok.lt _ v; dsimp only at this; omega)
  rw [e, Nat.mod_eq_of_lt hM]
  refine ⟨(o.ok.setChain hp v).setHash (i := h) (.inr rfl), fun w i hi => ?_⟩
  show upd t h p i = 0 ∨ hashAt src (upd t h p i) = i
  unfold upd; split
  · next e => exact .inr (hs.trans e.symm)
  · exact o.hashed w i hi

/-- What it computes from the 4 bytes at `p` is their hash. -/
theorem hash_of {src : List Byte} {m : Nat → Byte} {slo p : Nat} (mem : ∀ i, i < src.length → m (slo + i) = src.getD i 0) (h : p + 4 ≤ src.length) :
    hashAt src p = shr32 (mul32 (le m (slo + p) 4) 2654435761) 16 := by
  have l := le_lt m (slo + p) 4
  have e : le m (slo + p) 4 = (src.getD p 0).toNat + 256 * ((src.getD (p + 1) 0).toNat + 256 * ((src.getD (p + 2) 0).toNat + 256 * (src.getD (p + 3) 0).toNat)) := by
    rw [← mem p (by omega), ← mem (p + 1) (by omega), ← mem (p + 2) (by omega), ← mem (p + 3) (by omega)]; rfl
  unfold shr32 mul32 hashAt
  rw [shrw'.2, mulw'.2, ← e]; omega
theorem lo32_le (m : Nat → Byte) (a : Nat) : lo32 (le m a 4) = le m a 4 := by
  have l := le_lt m a 4; unfold lo32; rw [lo32'.2]; omega

theorem low_eq {b : Nat} (h : b < 9223372036854775808) :
    (if less b 65536 = true then 0 else (((b : Int) - ((65536 : Nat) : Int)) % W64).toNat) = b - 65536 := by
  rw [less_lt h (by omega)]; split
  · next w => simp only [decide_eq_true_eq] at w; omega
  · next w => simp only [decide_eq_true_eq] at w; omega

/-- The lower of two. -/
theorem csel_min {a b : Nat} (ha : a < 9223372036854775808) (hb : b < 9223372036854775808) : (if less a b = true then a else b) = min a b := by
  rw [less_lt ha hb]; split
  · next w => simp only [decide_eq_true_eq] at w; omega
  · next w => simp only [decide_eq_true_eq] at w; omega

/-! ### The list -/
/-- `n` matches of the list, from the `k`th on. -/
def rd (q : Nat → Nat) (k n : Nat) : List Match := (List.range n).map fun i => ⟨q (3 * (k + i)), q (3 * (k + i) + 1), q (3 * (k + i) + 2)⟩
theorem rd_length {q k n} : (rd q k n).length = n := by unfold rd; rw [List.length_map, List.length_range]
theorem rd_cons {q k n} : rd q k (n + 1) = ⟨q (3 * k), q (3 * k + 1), q (3 * k + 2)⟩ :: rd q (k + 1) n := by
  unfold rd; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (_ :: ·) (List.map_congr_left fun i _ => ?_)
  dsimp only [Function.comp]; rw [show k + (i + 1) = k + 1 + i by omega]

/-! ### What holds throughout -/
structure Lim (W : World) (src : List Byte) : Prop where
  shi : W.shi = W.slo + src.length
  shi' : W.shi < 281474976710656
  shq : W.seqs + 12 * W.room < 9223372036854775808
  sn' : W.sn + 14 ≤ src.length
  len : src.length < 2147483648
  /-- Every position fits in an entry. -/
  fit : src.length ≤ 256 ^ W.w
  d1 : 1 ≤ W.depth
  d2 : W.depth < 9223372036854775808
  lo : W.low ≤ W.si
  si : W.si < W.sn
  l3 : 3 ≤ W.longest
  l5 : W.low + W.longest + 5 ≤ src.length
  k : W.k < W.room
  k1 : W.longest ≠ 3 → W.room = 1
structure Fix (W : World) (src : List Byte) (s : St) : Prop where
  ax : s.ax = W.slo
  cx : s.cx = W.chain
  anc : s.anc = W.low
  ptr : s.ptr = W.seqs + 12 * W.k
  q : ∀ i, i < 3 * W.k → s.q i = W.q i
  mem : ∀ i, i < src.length → s.m (W.slo + i) = src.getD i 0
/-- `p` is a position that it may search. -/
structure Pos (W : World) (p : Nat) : Prop where
  ge : W.si ≤ p
  lt : p < W.sn
  at_ : W.longest ≠ 3 → p = W.si

/-- What it promises from here on: as in `Found.Ok`, for what is left of the list. The matches before this one stay. -/
def Post (W : World) (src : List Byte) (t : St) : Prop := (∀ i, i < 3 * W.k → t.q i = W.q i) ∧
  ∃ n, t.o0 = 12 * (W.k + n) ∧ Found.Ok W.was src W.si W.low W.sn W.longest (W.room - W.k) ⟨rd t.q W.k n, t.o1, ⟨t.t, t.u⟩⟩

/-- At `add`, with positions to add. -/
structure Add (arch : Arch) (W : World) (src : List Byte) (s : St) (S : Nat → Prop) : Prop where
  f : Fix W src s
  pos : posn arch s = W.si
  best : s.best = W.longest
  off : s.off = 0
  t : In W.was src ⟨s.t, s.u⟩ S s.bx
  lt : s.bx < W.si
/-- `more` says that going on after a match is right. -/
structure Ctx (arch : Arch) (C : Lab → List Ln) (W : World) (src : List Byte) : Prop extends Lim W src where
  more : ∀ e q s S, W.si < e → Lim (W.after e q) src → Add arch (W.after e q) src s S → Runs (machine W.env) C (Post (W.after e q) src) (C .L_add) s

/-- What a search from `p` has found: nothing, or a match of `n` bytes from `b` before `p`, `o` back. -/
def Best (W : World) (src : List Byte) (p n o b : Nat) : Prop :=
  (o = 0 ∧ n = W.longest) ∨ (o ≠ 0 ∧ W.longest < n ∧ b + 4 ≤ n ∧ W.low + b ≤ p ∧ Match.Ok src ⟨p - b, n, o⟩)
/-- Where the 4 bytes are that a longer match than `n` bytes must have, from `p`. -/
@[reducible] def tailAt (W : World) (p n : Nat) : Nat := n - (p - W.low) - 3
/-- During the walk from `p`, but for `cur`, which goes back with a match. -/
structure Wk (W : World) (src : List Byte) (s : St) (S : Nat → Prop) (p : Nat) : Prop where
  f : Fix W src s
  h : Pos W p
  pos : s.pos = p
  t : In W.was src ⟨s.t, s.u⟩ S (p + 1)
  b : Best W src p s.best s.off s.back
  ge : W.longest ≤ s.best
  le : W.low + s.best + 5 ≤ src.length
  mx : s.mx = maxLen W.sn p
  mb : s.mb = p - W.low
  bound : s.di = p - 65536
  r10 : s.r10 = W.slo + tailAt W p s.best
  si : s.si = Lz4.le s.m (W.slo + p + tailAt W p s.best) 4
/-- All that `Wk` sees. -/
@[reducible] def core (s : St) := ((s.ax, s.cx, s.anc, s.ptr, s.q, s.m), (s.pos, s.t, s.u, s.best, s.off, s.back), (s.mx, s.mb, s.di, s.r10, s.si))
theorem Wk.of {W src s s' S p} (i : Wk W src s S p) (e : core s' = core s) : Wk W src s' S p := by
  simp only [core, Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2, e3, e4, eq, e5⟩, ⟨e6, e7, e8, e9, e10, e11⟩, e12, e13, e14, e15, e16⟩ := e
  obtain ⟨⟨f1, f2, f3, f4, fq, f5⟩, h, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := i
  exact ⟨⟨e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4, by rw [eq]; exact fq, by rw [e5]; exact f5⟩, h, e6.trans i1, by rw [e7, e8]; exact i2, by rw [e9, e10, e11]; exact i3,
    by rw [e9]; exact i4, by rw [e9]; exact i5, e12.trans i6, e13.trans i7, e14.trans i8, by rw [e15, e9]; exact i9, by rw [e16, e5, e9]; exact i10⟩
/-- `c` is a candidate. -/
structure Cd (S : Nat → Prop) (p c : Nat) : Prop where
  s : S c
  pos : 0 < c
  lt : c < p
  win : p ≤ c + 65535

/-- `n` bytes from `p` on are those from `c` on, and `n` bytes before `p` those before `c`. -/
def Same (W : World) (m : Nat → Byte) (p c n : Nat) : Prop := ∀ i, i < n → m (W.slo + p + i) = m (W.slo + c + i)
def Back (W : World) (m : Nat → Byte) (p c n : Nat) : Prop := ∀ i, i < n → m (W.slo + p - (i + 1)) = m (W.slo + c - (i + 1))
/-- Together they are a match. -/
theorem mat {W src s S p c n b} (x : Lim W src) (f : Fix W src s) (hp : p < W.sn) (h : Same W s.m p c n) (k : Back W s.m p c b) (hc : Cd S p c) (hb : b ≤ c)
    (h4 : 4 ≤ n) (hn : n ≤ maxLen W.sn p) : Match.Ok src ⟨p - b, n + b, p - c⟩ := by
  have ⟨_, c1, c2, c3⟩ := hc
  have := x.sn'
  unfold maxLen at hn
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun i hi => ?_, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only at hi ⊢
  rw [← f.mem _ (by omega), ← f.mem _ (by omega)]
  by_cases q : i < b
  · have := k (b - 1 - i) (by omega)
    rwa [show W.slo + p - (b - 1 - i + 1) = W.slo + (p - b + i) by omega, show W.slo + c - (b - 1 - i + 1) = W.slo + (p - b + i - (p - c)) by omega] at this
  · have := h (i - b) (by omega)
    rwa [show W.slo + p + (i - b) = W.slo + (p - b + i) by omega, show W.slo + c + (i - b) = W.slo + (p - b + i - (p - c)) by omega] at this

/-- What a call is given. -/
structure Pre (W : World) (src : List Byte) (s : St) : Prop where
  c : Lim W src
  si : W.si = W.si0
  low : W.low = W.low0
  longest : W.longest = W.longest0
  k : W.k = 0
  st : W.from_ ≤ W.si
  t : ∃ S, In W.was src ⟨s.t, s.u⟩ S W.from_
  mem : ∀ i, i < src.length → s.m (W.slo + i) = src.getD i 0
end Lz4.HC
