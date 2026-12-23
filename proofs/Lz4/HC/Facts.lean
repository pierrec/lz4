import Lz4.Machine
import Lz4.Go.HC
/-! What the proof of `hcNext16` and `hcNext32` is about: what a call is given, what holds between blocks, and facts about it. -/
namespace Lz4.HC
open VG (Mem Addr Region InRegions)
open Lz4.Fast (low xor64 upd low_spec low_set le_eq)
open Lz4.Hc (Match Matches Tabs lim maxLen NextOk)

inductive Arg | src | hash | chain | seqs | from_ | si | anchor | sn | depth | runAt

/-- What does not change. `w` is the size of a table entry, 2 or 4, and `m` is memory. -/
structure World where
  (w slo shi hash chain seqs from_ si anc sn depth runAt : Nat)
  m : Nat → Byte
def World.arg (W : World) : Arg → Nat
  | .src => W.slo | .hash => W.hash | .chain => W.chain | .seqs => W.seqs | .from_ => W.from_ | .si => W.si | .anchor => W.anc
  | .sn => W.sn | .depth => W.depth | .runAt => W.runAt

/-- `w` bytes at `a` are in `src`. -/
@[reducible] def InS (W : World) (a w : Nat) : Prop := W.slo ≤ a ∧ a + w ≤ W.shi
/-! ### Bits -/
/-- The first byte that differs does. -/
theorem xor_diff {m : Nat → Byte} {a b : Nat} (h : le m a 8 ≠ le m b 8) :
    m (a + low (xor64 (le m a 8) (le m b 8)) / 8) ≠ m (b + low (xor64 (le m a 8) (le m b 8)) / 8) := by
  have la := le_lt m a 8; have lb := le_lt m b 8
  have hl := (Lz4.Fast.xor_bytes h).1
  have hx : xor64 (le m a 8) (le m b 8) = le m a 8 ^^^ le m b 8 := by unfold xor64; rfl
  rw [hx] at hl ⊢
  have hs := low_set (x := le m a 8 ^^^ le m b 8)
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
/-! ### The tables -/
/-- Adding position `p`. -/
theorem add_ok {t u : Nat → Nat} {S a h p M} (o : Tabs.Ok ⟨t, u⟩ S a) (hp : a ≤ p) (hh : h < 65536) (hM : p < M) :
    Tabs.Ok ⟨upd t h (p % M), upd u (p % 65536) (t h % M)⟩ (fun q => S q ∨ q = p) (p + 1) := by
  have v := o.hash h hh
  have e : t h % M = t h := Nat.mod_eq_of_lt (by rcases v with v | v
                                                 · dsimp only at v; omega
                                                 · have := o.lt _ v; dsimp only at this; omega)
  rw [e, Nat.mod_eq_of_lt hM]
  exact (o.setChain hp v).setHash (i := h) (.inr rfl)

/-! ### The matches -/
def rd (q : Nat → Nat) (k : Nat) : List Match := (List.range k).map fun i => ⟨q (3 * i), q (3 * i + 1), q (3 * i + 2)⟩
theorem rd_length {q k} : (rd q k).length = k := by simp [rd]
theorem rd_snoc {q q' : Nat → Nat} {k p n d} (h : ∀ i, i < 3 * k → q' i = q i) (h0 : q' (3 * k) = p) (h1 : q' (3 * k + 1) = n) (h2 : q' (3 * k + 2) = d) :
    rd q' (k + 1) = rd q k ++ [⟨p, n, d⟩] := by
  simp only [rd, List.range_succ, List.map_append, List.map_cons, List.map_nil, h0, h1, h2]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]
/-- A match of `n` bytes at `p`. -/
structure Mat (src : List Byte) (p n d : Nat) : Prop where
  o1 : 1 ≤ d
  o2 : d ≤ 65535
  o3 : d ≤ p
  eq : ∀ i, i < n → src.getD (p + i) 0 = src.getD (p + i - d) 0
theorem snoc {src : List Byte} {ml a e p n d} (h : Matches src a ml e) (hp : e ≤ p) (hn : 4 ≤ n) (m : Mat src p n d) (h1 : p + 12 ≤ src.length)
    (h2 : p + n + 5 ≤ src.length) : Matches src a (ml ++ [⟨p, n, d⟩]) (p + n) := by
  induction h with
  | nil => exact .cons hp hn m.o1 m.o2 m.o3 m.eq h1 h2 .nil
  | cons a1 a2 a3 a4 a5 a6 a7 a8 _ ih => exact .cons a1 a2 a3 a4 a5 a6 a7 a8 (ih hp)

/-! ### What holds throughout -/
structure Ctx (W : World) (src : List Byte) : Prop where
  shi : W.shi = W.slo + src.length
  smem : ∀ i, i < src.length → W.m (W.slo + i) = src.getD i 0
  shi' : W.shi < 281474976710656
  sn' : W.sn + 14 ≤ src.length
  len : src.length < 2147483648
  /-- Every position fits in an entry. -/
  fit : src.length ≤ 256 ^ W.w
  d1 : 1 ≤ W.depth
  d2 : W.depth < 9223372036854775808
  shq : W.seqs + 768 < 9223372036854775808
  st : W.from_ ≤ W.si
  an : W.anc ≤ W.si
  si : W.si ≤ 2 * src.length

structure Fix (W : World) (s : St) : Prop where
  ax : s.ax = W.slo
  dx : s.dx = W.chain
  hash : s.hash = W.hash
  sn : s.sn = W.sn
  depth : s.depth = W.depth
  mem : s.m = W.m
/-- `k` matches are in the list, and they end at `a`. -/
structure Got (W : World) (src : List Byte) (s : St) (k a : Nat) : Prop where
  anc : s.anc = a
  ptr : s.ptr = W.seqs + 12 * k
  ml : Matches src W.anc (rd s.q k) a
/-- `p` is where a call may be with `k` matches that end at `a`. -/
structure At (W : World) (k a p : Nat) : Prop where
  a : a ≤ p
  si : W.si ≤ p
  mv : k ≠ 0 → W.si < p

/-- What a call promises: as in `NextOk`, for its results. -/
def Post (W : World) (src : List Byte) (t : St) : Prop :=
  ∃ k e, t.o0 = 12 * k ∧ k ≤ 64 ∧ Matches src W.anc (rd t.q k) e ∧ At W k e t.o1 ∧ t.o1 ≤ 2 * src.length ∧
    (W.sn ≤ t.o1 ∨ (k = 64 ∧ t.o1 = e) ∨ (k < 64 ∧ t.o1 ≠ W.runAt)) ∧
    (t.o1 < W.sn → ∃ S, Tabs.Ok ⟨t.t, t.u⟩ S (lim (rd t.q k) t.o1))

theorem Matches.le {src a ml e} (h : Matches src a ml e) : a ≤ e := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons => omega

theorem Ctx.at_ (c : Ctx W src) {i} (hi : i < src.length) : W.m (W.slo + i) = src.getD i 0 := c.smem i hi

/-- At `search`, or where `index` is to go. -/
structure Srch (W : World) (src : List Byte) (s : St) (k a : Nat) : Prop where
  f : Fix W s
  g : Got W src s k a
  hk : k < 64
  p : At W k a s.bx
  sn : s.bx < W.sn
/-- After a candidate: the best match is `n` bytes at `d` back, or there is none, and `n` is 0. -/
structure Best (W : World) (src : List Byte) (s : St) (p n : Nat) : Prop where
  pos : s.pos = p
  sn : p < W.sn
  bx : s.bx = n
  max : n ≤ maxLen W.sn p
  four : n ≠ 0 → 4 ≤ n
  mat : n ≠ 0 → Mat src p n s.off

/-- During the walk from `p`, with a best match of `n` bytes. -/
structure Wk (W : World) (src : List Byte) (s : St) (k a : Nat) (S : Nat → Prop) (p n : Nat) : Prop where
  f : Fix W s
  g : Got W src s k a
  hk : k < 64
  h : At W k a p
  b : Best W src s p n
  lt : n < maxLen W.sn p
  mx : s.mx = maxLen W.sn p
  t : Tabs.Ok ⟨s.t, s.u⟩ S (p + 1)
  rp : s.r8 = W.slo + p
  tail : (n = 0 ∧ s.si = le W.m (W.slo + p) 4 ∧ s.r9 = W.slo) ∨ (n ≠ 0 ∧ s.r9 = W.slo + n - 3)
/-- `c` is a candidate. -/
structure Cd (S : Nat → Prop) (p c : Nat) : Prop where
  s : S c
  pos : 0 < c
  lt : c < p
  win : p ≤ c + 65535
theorem next_cd {t u S p c} (o : Tabs.Ok ⟨t, u⟩ S (p + 1)) (h : Cd S p c) : u (c % 65536) = 0 ∨ (S (u (c % 65536)) ∧ u (c % 65536) < c) :=
  o.chain c h.s (by have := h.win; omega)

/-- `n` bytes at `p` are those at `c`. -/
def Same (W : World) (p c n : Nat) : Prop := ∀ i, i < n → W.m (W.slo + p + i) = W.m (W.slo + c + i)
theorem Same.mat (x : Ctx W src) {S p c n} (h : Same W p c n) (hc : Cd S p c) (hp : p + n ≤ src.length) : Mat src p n (p - c) := by
  have ⟨_, c1, c2, c3⟩ := hc
  refine ⟨by omega, by omega, by omega, fun i hi => ?_⟩
  have := h i hi
  rw [Nat.add_assoc, Nat.add_assoc, x.at_ (by omega), x.at_ (by omega)] at this
  rw [this]; congr 1; omega

/-- What a call is given. -/
structure Pre (W : World) (src : List Byte) (s : St) : Prop where
  c : Ctx W src
  t : ∃ S, Tabs.Ok ⟨s.t, s.u⟩ S W.from_
  mem : s.m = W.m

theorem low_eq {b : Nat} (h : b < 9223372036854775808) :
    (if less b 65536 = true then 0 else (((b : Int) - ((65536 : Nat) : Int)) % W64).toNat) = b - 65536 := by
  rw [less_lt h (by omega)]; split
  · next w => simp only [decide_eq_true_eq] at w; omega
  · next w => simp only [decide_eq_true_eq] at w; omega

/-- During the walk from `p`, with a best match of `n` bytes. -/
structure Wl (W : World) (src : List Byte) (s : St) (k a : Nat) (S : Nat → Prop) (p n : Nat) : Prop where
  f : Fix W s
  g : Got W src s k a
  hk : k < 64
  h : At W k a p
  b : Best W src s p n
  lt : n < maxLen W.sn p
  mx : s.mx = maxLen W.sn p
  t : Tabs.Ok ⟨s.t, s.u⟩ S (p + 1)
  rp : s.r9 = W.slo + p
  low : s.di = p - 65536
  tail : (n = 0 ∧ s.si = le W.m (W.slo + p) 4 ∧ s.r10 = W.slo) ∨ (n ≠ 0 ∧ s.r10 = W.slo + n - 3)
/-- Go's argument at `off(FP)`, the same on both architectures. FP is 80 above SP on amd64 and 88 on arm64. -/
def Arg.off : Arg → Nat
  | .src => 0 | .hash => 8 | .chain => 16 | .seqs => 24 | .from_ => 32 | .si => 40 | .anchor => 48 | .sn => 56 | .depth => 64 | .runAt => 72
theorem Arg.off_le (a : Arg) : a.off ≤ 72 := by cases a <;> decide

/-- It is `NextOk`: a function whose results all meet it is one that `compressBlockHC_ok` takes. -/
theorem nextOk_of {max next} (h : ∀ src t S start si anchor sn depth runAt, src.length ≤ max → sn + 14 ≤ src.length → Tabs.Ok t S start → start ≤ si → anchor ≤ si →
    si ≤ 2 * src.length → 1 ≤ depth → Meets src si anchor sn runAt (next src t start si anchor sn depth runAt).1 (next src t start si anchor sn depth runAt).2.1
      (next src t start si anchor sn depth runAt).2.2) : NextOk max next :=
  fun src t S start si anchor sn depth runAt a b c d e f g => h src t S start si anchor sn depth runAt a b c d e f g

end Lz4.HC
