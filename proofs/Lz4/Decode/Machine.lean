import Lz4.Machine
/-! `decodeBlock` on the machine: its blocks, its arguments, and what does not change. -/
namespace Lz4.Decode

/-- amd64 alone has `farTail` and the last three. -/
inductive Lab
  | L_entry | L_apart | L_dstShort | L_srcShort | L_loop | L_slow | L_short | L_offset | L_close | L_closeSlow
  | L_lit15 | L_ext | L_ext65 | L_extLoop | L_extSlow | L_litExt | L_litExtLoop | L_literalsChecked | L_literalsLong | L_litLoop | L_lit
  | L_lit8 | L_lit4 | L_lit2 | L_lit1 | L_lit0 | L_match | L_matchSlow | L_matchLen | L_matchExtLoop | L_matchCheck | L_copyMatch | L_matchLoop
  | L_matchOther | L_wild | L_splat2 | L_splat4 | L_splat8 | L_splat | L_noSplat | L_multiple | L_multipleDone | L_double | L_doubleLoop | L_double16
  | L_tileStep | L_tile | L_tileLoop | L_tileCheck | L_tileEnd | L_tileLoop48 | L_tileCheck48 | L_far | L_farLong | L_farStart | L_farMultiple
  | L_farSetup64 | L_farLoop64 | L_farTail | L_farLoop | L_wildDone | L_tailMultiple | L_tailCopy | L_exact | L_bytes | L_exact16 | L_exact168
  | L_exact164 | L_exact162 | L_exact161 | L_exact160 | L_next | L_done | L_corrupt | L_litCall | L_dict | L_dictCopy | L_dictLoop | L_dictCall
  | L_dictShort | L_dictShort8 | L_dictShort4 | L_dictShort2 | L_dictShort1 | L_dictShort0 | L_dictDone | L_farAVX2 | L_farLoopAVX2
  | L_farLoopPrefetchW
inductive Arg | dstBase | dstLen | srcBase | srcLen | dictBase | dictLen
/-- Where Go puts them, from FP on. -/
def Arg.off : Arg → Nat | .dstBase => 0 | .dstLen => 8 | .srcBase => 24 | .srcLen => 32 | .dictBase => 48 | .dictLen => 56
theorem Arg.off_le (a : Arg) : a.off ≤ 56 := by cases a <;> decide
/-- The numbers in the frame, from its start up. There is none at 88, which `one` fills. -/
def slots : List N := [.mto, .mfrom, .mlen, .k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7, .one, .tail]
abbrev Ln := Line (Op Arg) CC Lab

/-- What does not change: where `dst` (from `org` to `hi`), `src` and `dict` start and end, and the features of an amd64 CPU. A match in
`dst` can go back to `lo`. That is `org`, unless `dst` comes right after `dict`: then it is the start of `dict`, which counts as part of
the output, and `klo` and `khi` say that nothing else is in `dict`. -/
structure World where
  (lo org hi slo shi klo khi : Nat)
  (avx2 pfw : Bool)
def World.arg (W : World) : Arg → Nat
  | .dstBase => W.org | .dstLen => W.hi - W.org | .srcBase => W.slo | .srcLen => W.shi - W.slo | .dictBase => W.klo | .dictLen => W.khi - W.klo + (W.org - W.lo)
/-- `w` bytes at `a` are in `dst`, or in what may be read. -/
@[reducible] def InD (W : World) (a w : Nat) : Prop := W.org ≤ a ∧ a + w ≤ W.hi
@[reducible] def Rd (W : World) (a w : Nat) : Prop := (W.lo ≤ a ∧ a + w ≤ W.hi) ∨ (W.slo ≤ a ∧ a + w ≤ W.shi) ∨ (W.klo ≤ a ∧ a + w ≤ W.khi)
/-- It loads from all three and stores to `dst`. It has no tables. -/
@[reducible] def World.env (W : World) : Env Arg where
  rd := Rd W
  wr := InD W
  arg := W.arg
  base _ := 0
  len _ := 0
  size _ := 2
  q := 0
  nq := 0
  feat := fun | .avx2 => W.avx2 | .pfw => W.pfw
  moves := true
end Lz4.Decode
