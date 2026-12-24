import Lz4.AMD64.HC.Code
import Lz4.ARM64.HC.Code
/-! The listings of the two architectures, which do the same steps on numbers that they keep in different places. The proofs are of both: they are about any `arch`, and take the
two cases only to run a block. -/
namespace Lz4.HC

def code16 : Arch → Lab → List Ln | .amd64 => AMD64.HC.code16 | .arm64 => ARM64.HC.code16
def code32 : Arch → Lab → List Ln | .amd64 => AMD64.HC.code32 | .arm64 => ARM64.HC.code32

/-- The code goes with the size of an entry. -/
def Is (arch : Arch) (W : World) (C : Lab → List Ln) : Prop := (C = code16 arch ∧ W.w = 2) ∨ (C = code32 arch ∧ W.w = 4)
/-- The position to search, at `search`: the only number that the two keep in different places. -/
@[reducible] def posn : Arch → St → Nat | .amd64, s => s.dx | .arm64, s => s.mb
end Lz4.HC
