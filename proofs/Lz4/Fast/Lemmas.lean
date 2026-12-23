import Lz4.Fast.Arch
import Lz4.Spec.Encode
/-! The tactics for the encoder's proof. -/
namespace Lz4.Fast

/-- Take the two cases. -/
macro "zc" : tactic => `(tactic| (cases ‹Arch› <;> (try dsimp only [offs, left, lim, next1, One] at *)))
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

theorem Tab.ent {t u p k} (h : Tab t u p) (hk : k < 65536) : ent (u (k / 32)) k (t k) 0 ≤ p := by
  unfold Lz4.ent; split
  · next b => exact h k hk b
  · omega
end Lz4.Fast
