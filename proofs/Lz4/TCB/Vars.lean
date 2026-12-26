import Lz4.TCB.Block
/-! **Trusted**: Go's values that the compressors' assembly works on, as lists and numbers. `Call.lean` says how memory holds them, and
`Go.lean` what they are in go2lean's model. -/
namespace Lz4
open Lz4.Block (Byte)

namespace Enc
/-- What the compressor works on. `inUse` may be nil. -/
structure Vars where
  dst : List Byte
  src : List Byte
  table : List Nat
  inUse : Option (List Nat)
end Enc

namespace Hc
/-- A match of `len` bytes at `pos`, equal to those `off` before them. -/
structure Match where
  pos : Nat
  len : Nat
  off : Nat
  deriving Repr, DecidableEq

/-- What the match finder works on: `seqs` is all of the list that it may write. -/
structure Vars where
  src : List Byte
  hash : List Nat
  chain : List Nat
  seqs : List Match
end Hc
end Lz4
