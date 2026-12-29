import Lz4.AMD64.Decode.Theorem
import Lz4.AMD64.Fast.Theorem
import Lz4.AMD64.HC.Theorem
import Lz4.ARM64.Decode.Theorem
import Lz4.ARM64.Fast.Theorem
import Lz4.ARM64.HC.Theorem
import Lz4.AMD64.XXH32.Theorem
import Lz4.ARM64.XXH32.Theorem
import VerifiedGarbage.TCB.X86_64.Encode
import VerifiedGarbage.TCB.AArch64.Encode
/-! The machine code of each proved listing, for check/match.py: Verified Garbage's encoding of each instruction, as bytes, and the number of
each branch's condition. -/
open Lz4 VG
deriving instance DecidableEq, Repr for Decode.Lab
deriving instance DecidableEq, Repr for Fast.Lab
deriving instance DecidableEq, Repr for HC.Lab
deriving instance DecidableEq, Repr for AMD64.XXH32.ZLab, AMD64.XXH32.ULab, ARM64.XXH32.ZLab, ARM64.XXH32.ULab
variable {I C L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def code (bs : List Nat) : String := "i " ++ " ".intercalate (bs.map toString)
def amd64 : AMD64.VI → String
  | .vg i => (i.encode.map (code ·.flatten)).getD "BAD"
  | .cmpBool .avx2 _ => "bool hasAVX2" | .cmpBool .pfw _ => "bool hasPrefetchW"
  | .prefetchw => code [0x0f, 0x0d, 0x8f, 0, 2, 0, 0]   -- 512(DI)
def arm64 (i : AArch64.Instr) : String := (i.encode.map fun ws => code (ws.flatMap (X86_64.Enc.le 4))).getD "BAD"
namespace XXH32
def amd64 : AMD64.XXH32.VI → String
  | .vg i => _root_.amd64 (.vg i)
  | .imul3w d a n => ((X86_64.Enc.legacy [] false [0x69] (X86_64.Enc.reg d) (.reg (X86_64.Enc.reg a)) (X86_64.Enc.le 4 n.toNat)).map code).getD "BAD"
def arm64 : ARM64.XXH32.VI → String
  | .vg i => _root_.arm64 i
  | .ldpw t1 t2 n off => word (0x29400000 ||| off / 4 * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index)
  | .stpw t1 t2 n off => word (0x29000000 ||| off / 4 * 2 ^ 15 ||| t2.index * 2 ^ 10 ||| n.index * 2 ^ 5 ||| t1.index)
  | .strwSp t off => word (0xB9000000 ||| off / 4 * 2 ^ 10 ||| 31 * 2 ^ 5 ||| t.index)
where word (w : Nat) : String := code (X86_64.Enc.le 4 w)
/-- For `CBZ` of a 64-bit register, 16 more than its number. No branch has the number 99. -/
def cond : AArch64.Cond → Nat | .hs => 2 | .lo => 3 | .lt => 11 | .zero .x r => 16 + r.index | _ => 99
end XXH32
def line (ins : I → String) (cc : C → Nat) : Line I C L → String
  | .i x => ins x | .jcc c l => s!"jcc {cc c} {name l}" | .jmp l => s!"jmp {name l}" | .call => "call" | .ret => "ret"
/-- Of the first `n` labels, but for those that the architecture does not have. match.py stops at a jump to one that is not here. -/
def dump (f : String) (ins : I → String) (cc : C → Nat) (n : Nat) (of : Nat → L) (code : L → List (Line I C L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (((List.range n).filter fun n => !(code (of n)).isEmpty).map fun n => s!"L {name (of n)}\n" ++ String.join ((code (of n)).map (line ins cc · ++ "\n"))))
#eval dump "amd64 decodeBlock" amd64 X86_64.Enc.cc 89 Decode.Lab.ofNat (AMD64.Decode.vcode true true)
#eval dump "amd64 compressBlockChunk" amd64 X86_64.Enc.cc 41 Fast.Lab.ofNat AMD64.Fast.vcode
#eval dump "amd64 hcNext16" amd64 X86_64.Enc.cc 22 HC.Lab.ofNat AMD64.HC.vcode16
#eval dump "amd64 hcNext32" amd64 X86_64.Enc.cc 22 HC.Lab.ofNat AMD64.HC.vcode32
#eval dump "arm64 decodeBlock" arm64 AArch64.Enc.cond 89 Decode.Lab.ofNat ARM64.Decode.vcode
#eval dump "arm64 compressBlockChunk" arm64 AArch64.Enc.cond 41 Fast.Lab.ofNat ARM64.Fast.vcode
#eval dump "arm64 hcNext16" arm64 AArch64.Enc.cond 22 HC.Lab.ofNat ARM64.HC.vcode16
#eval dump "arm64 hcNext32" arm64 AArch64.Enc.cond 22 HC.Lab.ofNat ARM64.HC.vcode32
#eval dump "amd64 ChecksumZero" XXH32.amd64 X86_64.Enc.cc 6 AMD64.XXH32.ZLab.ofNat AMD64.XXH32.zero
#eval dump "amd64 update" XXH32.amd64 X86_64.Enc.cc 4 AMD64.XXH32.ULab.ofNat AMD64.XXH32.update
#eval dump "arm64 ChecksumZero" XXH32.arm64 XXH32.cond 6 ARM64.XXH32.ZLab.ofNat ARM64.XXH32.zero
#eval dump "arm64 update" XXH32.arm64 XXH32.cond 4 ARM64.XXH32.ULab.ofNat ARM64.XXH32.update
