import Lz4.Machine
/-! `compressBlockChunk` on the machine: its blocks, which are the same on both architectures, and what does not change. -/
namespace Lz4.Fast

inductive Lab
  | L_entry | L_loop | L_try_match2 | L_try_match3 | L_no_match | L_match_found_2 | L_match_found_3 | L_match_found | L_back_loop
  | L_back_done | L_fwd_diff8 | L_fwd_done | L_copy_literals | L_copy_lit_done | L_mlen_done | L_done | L_short_buf | L_fwd_long | L_fwd_loop32
  | L_fwd_diff32_8 | L_fwd_diff32_16 | L_fwd_diff32_24 | L_fwd_loop8_setup | L_fwd_loop8 | L_lit_len_long | L_lit_len_loop | L_lit_len_last
  | L_copy_lit_big | L_copy_lit_gt32 | L_copy_lit_loop32 | L_copy_lit_tail16 | L_copy_lit_small_tight | L_copy_lit_byte_loop | L_mlen_long
  | L_mlen_loop8 | L_mlen_loop | L_mlen_last | L_loop_nobits | L_try_match2_nobits | L_try_match3_nobits | L_no_match_nobits
abbrev Ln := Line (Op Arg) CC Lab
/-- The sizes of entries of the hash table, which is `t`, and of the bitmap of those in use, `u`. -/
def size : Tb → Nat | .t => 2 | .u => 4
/-- It loads from `src` and stores to `dst`. -/
@[reducible] def World.env (W : World) : Env Arg where
  rd := InS W
  wr := InD W
  arg := W.arg
  base := fun | .t => W.tab | .u => W.use
  len := fun | .t => 65536 | .u => W.ul
  size := size
  q := 0
  nq := 0
end Lz4.Fast
