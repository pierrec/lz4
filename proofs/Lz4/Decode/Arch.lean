import Lz4.AMD64.Decode.Code
import Lz4.ARM64.Decode.Code
/-! The listings of the two architectures. As in `Fast/Arch.lean`. -/
namespace Lz4.Decode

def code : Arch → Lab → List Ln | .amd64 => AMD64.Decode.code | .arm64 => ARM64.Decode.code
/-- A run from `l` on. -/
abbrev At (a : Arch) (W : World) (Q : St → Prop) (l : Lab) (s : St) : Prop := Runs (machine W.env) (code a) Q (code a l) s
/-- Where the first lap of a long copy ends. The only number that the two keep in different places. -/
@[reducible] def lapEnd : Arch → St → Nat | .amd64, s => s.r12 | .arm64, s => s.r14
end Lz4.Decode
