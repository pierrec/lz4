import Lz4.HC.Facts
/-! `hcNext16` and `hcNext32` on the machine: their blocks, which are the same on both architectures, and what does not change. -/
namespace Lz4.HC

inductive Lab
  | L_entry | L_index | L_insert | L_search | L_add | L_walk | L_reject | L_walked | L_miss | L_end | L_run | L_compare | L_compare8 | L_found
  | L_differ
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
  nq := 768
end Lz4.HC
