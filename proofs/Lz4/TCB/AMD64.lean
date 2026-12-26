import Lz4.TCB.Cpu
import Lz4.TCB.Call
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

abbrev cpu : Cpu State VI Cond := { exec := vexec, cond := eval }

/-- `v` as `Call.lean` sees it, with the 64 bytes of the frame that hold numbers. -/
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.gpr .rsp, 80, 0, [⟨v.gpr .rsp, 64⟩], [v.gpr .rbp]⟩
/-- The same for `decodeBlock`, whose frame holds 104 bytes of them. -/
abbrev Decode.call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.gpr .rsp, 120, 0, [⟨v.gpr .rsp, 104⟩], [v.gpr .rbp]⟩
/-- The machine that it runs on, which has `runtime·memmove`. -/
abbrev Decode.cpu (S : Nat) : Cpu State VI Cond :=
  { AMD64.cpu with callOk := fun s => (Decode.call s).MoveOk, called := fun s t => (Decode.call s).Moved S (Decode.call t) }
end Lz4.AMD64
