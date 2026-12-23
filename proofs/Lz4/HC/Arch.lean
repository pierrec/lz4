import Lz4.AMD64.HC.Code
import Lz4.ARM64.HC.Code
/-! The listings of the two architectures, which do the same steps on numbers that they keep in different places. The proofs are of both: they are about any `arch`, and take the
two cases only to run a block. -/
namespace Lz4.HC

def code16 : Arch → Lab → List Ln | .amd64 => AMD64.HC.code16 | .arm64 => ARM64.HC.code16
def code32 : Arch → Lab → List Ln | .amd64 => AMD64.HC.code32 | .arm64 => ARM64.HC.code32

/-! What the two keep in different places. -/
/-- The position that `insert` is at. -/
@[reducible] def ins : Arch → St → Nat | .amd64, s => s.si | .arm64, s => s.pos
/-- amd64 loads the hash table's address from its frame, for `insert` and for `add`. -/
@[reducible] def InsT : Arch → World → St → Prop | .amd64, W, s => s.cx = W.hash | .arm64, _, _ => True
@[reducible] def AddT : Arch → World → St → Prop | .amd64, W, s => s.r8 = W.hash | .arm64, _, _ => True
end Lz4.HC
