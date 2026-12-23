import Lz4.AMD64.Fast.Code
import Lz4.ARM64.Fast.Code
/-! The listings of the two architectures, which do the same steps on numbers that they keep in different places. The proofs are of
both: they are about any `arch`, and take the two cases only to run a block. -/
namespace Lz4.Fast

def code : Arch → Lab → List Ln | .amd64 => AMD64.Fast.code | .arm64 => ARM64.Fast.code
/-- A run from `l` on. -/
abbrev At (a : Arch) (W : World) (Q : St → Prop) (l : Lab) (s : St) : Prop := Runs (machine W.env) (code a) Q (code a l) s

/-! What the two keep in different places: a match's offset until `fwd_done`, and in the copy of the literals how many are left, the
end of `dst`, and where the next one is. -/
@[reducible] def offs : Arch → St → Nat | .amd64, s => s.di | .arm64, s => s.off
@[reducible] def left : Arch → St → Nat | .amd64, s => s.r9 | .arm64, s => s.ll
@[reducible] def lim : Arch → St → Nat | .amd64, s => s.r12 | .arm64, s => s.end_
@[reducible] def next1 : Arch → St → Nat | .amd64, s => s.di | .arm64, s => s.anc
/-- arm64 keeps 1 in a register. -/
@[reducible] def One : Arch → St → Prop | .amd64, _ => True | .arm64, s => s.one = 1
end Lz4.Fast
