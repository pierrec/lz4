import Lz4.HC.Arch
/-! The tactics for the HC match finders' proof. As in `Fast/Lemmas.lean`. -/
namespace Lz4.HC

/-- Take the two cases. -/
macro "zc" : tactic => `(tactic| (cases ‹Arch› <;> (try dsimp only [ins, InsT, AddT] at *)))
/-- Show a block. -/
macro "uz" : tactic => `(tactic|
  conv => arg 4; dsimp only [code16, code32]; first | unfold AMD64.HC.code16 | unfold AMD64.HC.code32 | unfold ARM64.HC.code16
                                                    | unfold ARM64.HC.code32)
/-- Run a step. -/
macro "z1" : tactic => `(tactic|
  (refine step (by first
      | exact trivial
      | exact rfl
      | (dsimp only [ok, World.env, InS, St.fl, St.set, St.get, St.src, St.idx, St.ea]; nw; omega)) ?_
   dsimp only [next, World.env, cmpfl, zfl, subv, holds, St.tab, St.setTab, St.setOut, St.fl, St.set, St.get, St.src, St.idx, St.ea, World.arg, Option.map, Option.bind]
   nw))
set_option hygiene false in
/-- Run on, to a branch, or to a step that needs something said of a number first. No step changes memory. -/
macro "zs" : tactic => `(tactic| (repeat z1) <;> try simp only [mem])
set_option hygiene false in
/-- Memory is what it was. -/
macro "sm" : term => `(by first | exact mem | exact rfl)
/-- Go both ways at a branch. -/
macro "zj" h:ident : tactic => `(tactic|
  (refine br _ rfl ?_ ?_ <;> intro $h:ident <;>
   try simp (disch := omega) only [Option.map_some, Option.bind_some, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_false_iff,
     decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false, less_lt] at $h:ident <;>
   try dsimp only))
end Lz4.HC
