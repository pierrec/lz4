import Lz4.ARM64.Decode.Theorem
import Lz4.ARM64.Fast.Theorem
import Lz4.ARM64.HC.Theorem
import VerifiedGarbage.TCB.AArch64.Encode
/-! Verified Garbage's encoding of each proved instruction, for check/match.py. As in DumpAmd64.lean. -/
open Lz4.ARM64 VG.AArch64
deriving instance DecidableEq, Repr for Lz4.Decode.Lab
deriving instance DecidableEq, Repr for Lz4.Fast.Lab
deriving instance DecidableEq, Repr for Lz4.HC.Lab
variable {L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def line : Lz4.Line Instr CondCode L → String
  | .i x => match x.encode with | some ws => "i " ++ String.intercalate " " (ws.map toString) | none => "BAD"
  | .jcc c l => s!"jcc {Enc.cond c} {name l}" | .jmp l => s!"jmp {name l}" | .call => "call" | .ret => "ret"
def dump (f : String) (n : Nat) (of : Nat → L) (code : L → List (Lz4.Line Instr CondCode L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (((List.range n).filter fun n => !(code (of n)).isEmpty).map fun n => s!"L {name (of n)}\n" ++ String.join ((code (of n)).map (line · ++ "\n"))))
#eval dump "decodeBlock" 88 Lz4.Decode.Lab.ofNat (Decode.vcode)
#eval dump "compressBlockChunk" 41 Lz4.Fast.Lab.ofNat Fast.vcode
#eval dump "hcNext16" 22 Lz4.HC.Lab.ofNat HC.vcode16
#eval dump "hcNext32" 22 Lz4.HC.Lab.ofNat HC.vcode32
