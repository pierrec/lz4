import Lz4.TCB.Cpu
import Lz4.TCB.Call
import VerifiedGarbage.TCB.AArch64.Isa
/-! **Trusted**: Verified Garbage's arm64 machine, its `State`, `exec` and `CondCode.holds`, unmodified. -/
namespace Lz4.ARM64
open VG VG.AArch64

abbrev cpu : Cpu State Instr CondCode := { exec := exec, cond := fun c s => some (c.holds s) }

/-- `v` as `Call.lean` sees it. FP is 88 above SP: 80 bytes that hold the frame and R30, and the word below the arguments. The
code does not use the frame. -/
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.sp, 88, 8, [], [v.gpr .x28, v.gpr .x29]⟩
/-- The same for `decodeBlock`, whose frame is 128 bytes. It keeps numbers in 104 of them, above R30, which the prologue saved at SP. -/
abbrev Decode.call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.sp, 136, 8, [⟨v.sp + 8, 104⟩], [v.gpr .x28, v.gpr .x29]⟩
/-- The machine that it runs on, which has `runtime·memmove`. -/
abbrev Decode.cpu (S : Nat) : Cpu State Instr CondCode :=
  { ARM64.cpu with callOk := fun s => (Decode.call s).MoveOk, called := fun s t => (Decode.call s).Moved S (Decode.call t) }
end Lz4.ARM64
