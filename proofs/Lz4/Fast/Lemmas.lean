import Lz4.Fast.Arch
import Lz4.Spec.Encode
/-! The tactics for the encoder's proof. -/
namespace Lz4.Fast

/-- Take the two cases. -/
macro "zc" : tactic => `(tactic| (cases ‹Arch› <;> (try dsimp only [offs, left, lim, next1, One] at *)))
/-- Take the four, with the two copies of the search. -/
macro "zc2" : tactic => `(tactic|
  (cases ‹Arch› <;> cases ‹Bool› <;> (try dsimp only [offs, left, lim, next1, One, loop, match2, match3, miss] at *)))
/-- The numbers of a state that an instruction left. -/
macro "dz" : tactic => `(tactic| try dsimp only [offs, left, lim, next1])
/-- One of those numbers has not changed. `rfl` would first try whether the whole state has not. -/
macro "lz" : term => `(by dsimp only [offs, left, lim, next1] <;> exact rfl)
/-- Show a block. -/
macro "uz" : tactic => `(tactic|
  (try unfold At
   conv => arg 4; dsimp only [code]; first | unfold AMD64.Fast.code | unfold ARM64.Fast.code))
set_option hygiene false in
/-- Run a step. -/
macro "z1" : tactic => `(tactic|
  (refine step (by first
      | exact trivial
      | exact rfl
      | (dsimp only [ok, World.env, InD, InS, St.getx, St.setx, St.fl, St.set, St.set?, St.get, St.src, St.idx, St.ea]; nw; omega)
      | exact fun h => (by first | cases h | exact one)) ?_
   dsimp only [next, World.env, cmpfl, zfl, subv, holds, St.getx, St.setx, St.tab, St.setTab, St.setOut, St.fl, St.set, St.set?, St.get, St.src, St.idx, St.ea, World.arg,
     Option.map, Option.bind]
   nw))
macro "zs" : tactic => `(tactic| repeat z1)
/-- Go both ways at a branch. -/
macro "zj" h:ident : tactic => `(tactic|
  (refine br _ rfl ?_ ?_ <;> intro $h:ident <;>
   try simp only [Option.map_some, Option.bind_some, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_false_iff,
     decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false] at $h:ident <;>
   try dsimp only))

/-- What a lookup of entry `k` gives. -/
@[reducible] def entu (z : Bool) (u : Nat → Nat) (k x : Nat) : Nat := match z with | false => Lz4.ent (u (k / 32)) k x 0 | true => x
theorem Tab.ent {n t u p k} (h : Tab n t u p) (z : Bool) (hz : z = true → n) (hk : k < 65536) : entu z u k (t k) ≤ p := by
  cases z
  · dsimp only [entu]; unfold Lz4.ent; split
    · next b => exact h k hk (.inr b)
    · omega
  · exact h k hk (.inl (hz rfl))
/-- The second of two lookups, of entry `l`, as if the first one had not stored to `k`. Without the bitmap that takes no comparison. -/
@[reducible] def ent2 (z : Bool) (t u : Nat → Nat) (k l : Nat) : Nat := match z with
  | false => if decide (k = l) = true then entu false u k (t k) else entu false (updu false u k) l (t l)
  | true => t l
theorem Tab.two {n t u p k l} (h : Tab n t u p) (z : Bool) (hz : z = true → n) (hk : k < 65536) (hl : l < 65536) :
    ent2 z t u k l ≤ p := by
  cases z
  case true => exact h.ent true hz hl
  dsimp only [ent2]
  by_cases e : k = l
  · rw [ite_eq_left (by simpa using e)]; exact h.ent false hz hk
  · rw [ite_eq_right (by simpa using e)]
    have := (h.put false hz (k := k) (v := 0) (Nat.zero_le _)).ent false hz hl
    rwa [show upd t k (0 % 256 ^ 2) l = t l from ite_eq_right (fun q => e q.symm)] at this
end Lz4.Fast
