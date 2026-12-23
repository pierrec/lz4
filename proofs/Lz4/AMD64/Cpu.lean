import Lz4.Cpu
import VerifiedGarbage.TCB.X86_64.Isa
/-! **Trusted**: Verified Garbage's x86-64 machine, its `State`, `exec` and `eval` unmodified, with the instructions that it does not
have. -/
namespace Lz4.AMD64
open VG VG.X86_64

/-- Verified Garbage's instructions, and the ones it lacks. -/
inductive VI
  | vg (i : Instr)
  /-- `CMP m8, 0` of the Go bool for `f`, which nothing writes meanwhile: 1 if `b`, else 0. -/
  | cmpBool (f : Feat) (b : Bool)
  /-- `PREFETCHW`: a hint. -/
  | prefetchw

def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .cmpBool _ b, s => some (s.setFlags (some false) (some false) (some !b) (some false))
  | .prefetchw, s => some s

/-- `k(SP)`. -/
def spOp (k : Nat) : MemOp := ⟨.rsp, none, 1, (k : Int)⟩
abbrev cpu : Cpu State VI Cond := { exec := vexec, cond := eval }
end Lz4.AMD64
