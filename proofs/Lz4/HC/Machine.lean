import Lz4.Machine
/-! `hcNext16` and `hcNext32` on the machine: what a call is given, and their blocks, which are the same on both architectures. -/
namespace Lz4.HC

inductive Arg | src | hash | chain | seqs | from_ | si | low | sn | longest | depth | room
/-- Go's argument at `off(FP)`, the same on both architectures. FP is 80 above SP on amd64 and 88 on arm64. -/
def Arg.off : Arg → Nat
  | .src => 0 | .hash => 8 | .chain => 16 | .seqs => 24 | .from_ => 32 | .si => 40 | .low => 48 | .sn => 56 | .longest => 64 | .depth => 72 | .room => 80
theorem Arg.off_le (a : Arg) : a.off ≤ 80 := by cases a <;> decide

/-- What does not change while it looks for one match. `w` is the size of a table entry, 2 or 4, and `room` the number of matches that the
list has room for. -/
structure World where
  (w slo shi hash chain seqs from_ si0 low0 sn longest0 depth room : Nat)
  /-- `si`, `low` and `longest` are the arguments for the first match, and for a later one what they would be in a call for it. -/
  (si low longest : Nat)
  /-- It has found `k` matches before this one. They are in the list, which is `q`. -/
  k : Nat
  q : Nat → Nat
  /-- The tables were `Hashed` before the call. -/
  was : Prop
def World.arg (W : World) : Arg → Nat
  | .src => W.slo | .hash => W.hash | .chain => W.chain | .seqs => W.seqs | .from_ => W.from_ | .si => W.si0 | .low => W.low0
  | .sn => W.sn | .longest => W.longest0 | .depth => W.depth | .room => 12 * W.room
/-- After a match that ends at `e`. -/
@[reducible] def World.after (W : World) (e : Nat) (q : Nat → Nat) : World := { W with si := e, low := e, longest := 3, k := W.k + 1, q := q }

/-- `w` bytes at `a` are in `src`. -/
@[reducible] def InS (W : World) (a w : Nat) : Prop := W.slo ≤ a ∧ a + w ≤ W.shi

inductive Lab
  | L_entry | L_add | L_insert | L_search | L_walk | L_reject | L_walked | L_miss | L_none | L_compare | L_first | L_long | L_compare8 | L_differ
  | L_backward | L_back8 | L_backDiffer | L_back1 | L_backByte | L_backDone | L_better | L_found
abbrev Ln := Line (Op Arg) CC Lab
/-- It loads from `src`, and stores nothing there. The hash table is `t`, and the chain `u`. -/
@[reducible] def World.env (W : World) : Env Arg where
  rd := InS W
  wr := fun _ _ => False
  arg := W.arg
  base := fun | .t => W.hash | .u => W.chain
  len := fun _ => 65536
  size := fun _ => W.w
  q := W.seqs
  nq := 12 * W.room
end Lz4.HC
