import internal.lz4block.lz4block_gen
/-! **Trusted**: an `hcSeq`, as go2lean models it. It is not in `Go.lean`, which the model imports. -/
namespace internal.lz4block
def triple (s : hcSeq) : Int × Int × Int := (s.pos.toInt, s.mLen.toInt, s.offset.toInt)
end internal.lz4block
