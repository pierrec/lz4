import Lz4.Block
import Lz4.TCB.Encode
/-! **Trusted**: what turns the values of lz4's own Lean specification of the block format, `contrib/verified/spec` there, into those here. -/
namespace Lz4.Upstream
/-- Bytes, as a list. -/
def list (a : Array UInt8) : List Block.Byte := a.toList.map (·.toBitVec)
/-- Its decoder without the rules for the end of a block, which it lets a decoder leave out. An offset of 0 is an error. -/
def anyEnd : DecoderConfig := { allowZeroOffset := false, requireEndConditions := false }
end Lz4.Upstream
