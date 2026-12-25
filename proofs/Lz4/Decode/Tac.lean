import Lz4.Decode.Arch
/-! The spec of a match copy, and what the block proofs share. -/
namespace Lz4.Decode

/-- The bytes a match copy leaves: before `D` what was there, and from `D` on
each byte is the one `off` before it. This is LZ4's definition of a match. -/
def spec (M : Nat → Byte) (D off i : Nat) : Byte :=
  if _h : D ≤ i ∧ 0 < off ∧ off ≤ i then spec M D off (i - off) else M i
termination_by i
decreasing_by omega

def Mul (off k : Nat) : Prop := ∃ q, k = q * off
theorem Mul.one {o} : Mul o o := ⟨1, by omega⟩
theorem Mul.zero {o} : Mul o 0 := ⟨0, by omega⟩
theorem Mul.add {o a b} : Mul o a → Mul o b → Mul o (a + b)
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p + q, by rw [Nat.add_mul, hp, hq]⟩
theorem Mul.mul {o a} (q : Nat) : Mul o a → Mul o (a * q) | ⟨p, hp⟩ => ⟨p * q, by rw [hp, Nat.mul_right_comm]⟩
theorem Mul.of_eq {o a b} (h : Mul o a) (e : b = a) : Mul o b := e ▸ h

/-- The facts of one match: `n` bytes to `D` from `off` before it, in dst. -/
structure Cx (W : World) (D off n : Nat) : Prop where
  off0 : 0 < off
  n0 : 0 < n
  lo : W.lo + off ≤ D
  hi : D + n ≤ W.hi
  top : W.hi < 9223372036854775808
  /-- `LEAQ -32(R13), R12` must not wrap. -/
  bot : 32 ≤ W.org
  org : W.org ≤ D

theorem spec_per {M D off k x y} (h0 : 0 < off) (hk : Mul off k) (hx : D ≤ x + off) (e : y = x + k) :
    spec M D off x = spec M D off y := by
  obtain ⟨q, rfl⟩ := hk
  subst e
  induction q with
  | zero => simp
  | succ q ih =>
    have e : x + (q + 1) * off = x + q * off + off := by rw [Nat.add_mul]; omega
    rw [ih, e]; conv => rhs; unfold spec
    rw [dite_eq_left (show D ≤ x + q * off + off ∧ 0 < off ∧ off ≤ x + q * off + off by omega), Nat.add_sub_cancel]

def Agree (M : Nat → Byte) (D off : Nat) (m : Nat → Byte) (p : Nat) : Prop :=
  ∀ i, i < p → m i = spec M D off i

/-- The blocks of the match copy. -/
def Lab.copies : Lab → Bool
  | .L_copyMatch | .L_matchLoop | .L_matchOther | .L_wild | .L_splat2 | .L_splat4 | .L_splat8 | .L_splat | .L_noSplat | .L_multiple | .L_multipleDone
  | .L_double | .L_doubleLoop | .L_double16 | .L_tileStep | .L_tile | .L_tileLoop | .L_tileCheck | .L_tileEnd | .L_tileLoop48 | .L_tileCheck48
  | .L_far | .L_farLong | .L_farStart | .L_farMultiple | .L_farSetup64 | .L_farLoop64 | .L_farTail | .L_farLoop | .L_wildDone | .L_tailMultiple
  | .L_tailCopy | .L_exact | .L_bytes | .L_exact16 | .L_exact168 | .L_exact164 | .L_exact162 | .L_exact161 | .L_exact160 | .L_farAVX2
  | .L_farLoopAVX2 | .L_farLoopPrefetchW => true
  | _ => false
/-- The match copy alone, which returns where it would go on to `next`. -/
def copy (a : Arch) (l : Lab) : List Ln := match l with | .L_next => [.ret] | l => if l.copies = true then code a l else []
theorem copy_eq {a l} (h : l.copies = true) : copy a l = code a l := by cases l <;> first | rfl | cases h
abbrev Copies (a : Arch) (W : World) (Q : St → Prop) (l : Lab) (s : St) : Prop := Runs (machine W.env) (copy a) Q (copy a l) s

/-- Show a block. -/
macro "uz" : tactic => `(tactic|
  (try unfold At
   try unfold Copies
   conv => arg 4; (try rw [copy_eq rfl]); dsimp only [code]; first | unfold AMD64.Decode.code | unfold ARM64.Decode.code))
/-- Run a step, whose bounds omega proves from the context. -/
macro "z1" : tactic => `(tactic|
  (refine step (by first
      | exact trivial
      | (dsimp only [ok, World.env, Rd, InD, St.set, St.get, St.setx, St.getx, St.src, St.fl, St.idx, St.ea]; nw; omega)) ?_
   dsimp only [next, World.env, World.arg, cmpfl, zfl, subv, St.set, St.get, St.setx, St.getx, St.setOut, St.src, St.fl, St.idx, St.ea]
   nw))
/-- Run on to a jump. -/
macro "zs" : tactic => `(tactic| repeat z1)
/-- Go both ways at a branch. -/
macro "zj" h:ident : tactic => `(tactic|
  (refine br _ rfl ?_ ?_ <;> intro $h:ident <;>
   try simp only [Option.map_some, Option.bind_some, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_false_iff,
     decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false] at $h:ident <;>
   try dsimp only))
theorem isLd {E : Env Arg} {code : Lab → List Ln} {Q s c i} (_ : match i with | .ld .. | .ldx .. | .ldx2 .. => True | _ => False)
    (h : Runs (machine E) code Q (.i i :: c) s) : Runs (machine E) code Q (.i i :: c) s := h
theorem isSt {E : Env Arg} {code : Lab → List Ln} {Q s c i} (_ : match i with | .st .. | .stx .. | .stx2 .. => True | _ => False)
    (h : Runs (machine E) code Q (.i i :: c) s) : Runs (machine E) code Q (.i i :: c) s := h
theorem isOp {E : Env Arg} {code : Lab → List Ln} {Q s c i} (_ : match i with | .ld .. | .ldx .. | .ldx2 .. | .st .. | .stx .. | .stx2 .. => False | _ => True)
    (h : Runs (machine E) code Q (.i i :: c) s) : Runs (machine E) code Q (.i i :: c) s := h
/-- Run on until some loads and then some stores are done. -/
macro "zm" : tactic => `(tactic| ((repeat (refine isOp trivial ?_; z1)); (repeat (refine isLd trivial ?_; z1)); refine isSt trivial ?_; z1; (repeat (refine isSt trivial ?_; z1))))

/-- From here on only this much is known of the memory. -/
theorem Runs.cut {code : Lab → List Ln} {E : Env Arg} {Q c} {s : St} {M D off} (q : Nat) (hA : Agree M D off s.m q)
    (h : ∀ m, Agree M D off m q → Runs (machine E) code Q c { s with m := m }) : Runs (machine E) code Q c s := h s.m hA

set_option hygiene false in
/-- The bytes after some stores: each is one that was right (`hA`), or a copy
of one, `hk` further back. -/
macro "bytes" hk:term : tactic => `(tactic|
  (intro i hi
   dsimp only [put] at hi ⊢
   repeat' first
     | split
     | (rw [byte_le _ _ (by omega)]; try dsimp only [put])
   all_goals first
     | (exfalso; omega)
     | exact hA i (by omega)
     | (rw [hA _ (by omega)]; exact spec_per o0 $hk (by omega) (by omega))))
set_option hygiene false in
macro "bytes0" : tactic => `(tactic| exact fun i hi => hA i (by (try dsimp only at hi); omega))
set_option hygiene false in
macro "open_w" : tactic => `(tactic|
  (obtain ⟨cx, e13, e10, tl, rm⟩ := w; have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx; uz))
set_option hygiene false in
/-- `Wild` of a later state. -/
macro "w'" : term => `(⟨cx, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, rm⟩)
macro "arith" : tactic => `(tactic| all_goals (try dsimp only) <;> try omega)
set_option hygiene false in
macro "cut" q:term "," hk:term : tactic => `(tactic|
  (refine Runs.cut (M := M) (D := D) (off := off) $q (by bytes $hk) ?_
   clear hA; intro m hA; try dsimp only))
end Lz4.Decode
