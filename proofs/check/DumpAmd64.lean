import Lz4.AMD64.Decode.Theorem
import Lz4.AMD64.Fast.Theorem
import Lz4.AMD64.HC.Theorem
import VerifiedGarbage.TCB.X86_64.Print
/-! Verified Garbage's Intel text of each proved instruction, for check/match.py. -/
open Lz4.AMD64 VG.X86_64
deriving instance DecidableEq, Repr for Lz4.Decode.Lab
deriving instance DecidableEq, Repr for Lz4.Fast.Lab
deriving instance DecidableEq, Repr for Lz4.HC.Lab
variable {L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def ins : VI → String
  | .vg i => "i " ++ "; ".intercalate (i.ins.map Ins.intel)
  | .cmpBool .avx2 _ => "bool hasAVX2" | .cmpBool .pfw _ => "bool hasPrefetchW" | .prefetchw => "i PREFETCHW"
def line : Lz4.Line VI Cond L → String
  | .i x => ins x | .jcc c l => s!"jcc {c.name} {name l}" | .jmp l => s!"jmp {name l}" | .call => "call" | .ret => "ret"
/-- Of the first `n` labels, but for those that the architecture does not have. match.py stops at a jump to one that is not here. -/
def dump (f : String) (n : Nat) (of : Nat → L) (code : L → List (Lz4.Line VI Cond L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (((List.range n).filter fun n => !(code (of n)).isEmpty).map fun n => s!"L {name (of n)}\n" ++ String.join ((code (of n)).map (line · ++ "\n"))))
#eval dump "decodeBlock" 79 Lz4.Decode.Lab.ofNat (Decode.vcode true true)
#eval dump "compressBlockChunk" 37 Lz4.Fast.Lab.ofNat Fast.vcode
#eval dump "hcNext16" 15 Lz4.HC.Lab.ofNat HC.vcode16
#eval dump "hcNext32" 15 Lz4.HC.Lab.ofNat HC.vcode32
