import Lz4.ARM64.Link
import Lz4.Decode.Call
/-! `decodeBlock`, proved on Verified Garbage's arm64 state and instructions. `L` says where the function has its frame, arguments
and results. -/
namespace Lz4.ARM64.Decode
open Lz4.Decode
open VG VG.AArch64

def L (S : Nat) : Layout Arg := lay 8 S
/-- The decoder in Verified Garbage's instructions. `all` says that no step is without them. -/
def vcode : Lab → List (Line Instr CondCode Lab) := linesOf (trans regs (L 0) fun _ => 2) cc code
theorem all (l : Lab) : (lines (trans regs (L 0) fun _ => 2) cc (code l)).isSome = true := by cases l <;> decide +kernel
/-- The stack that `memmove` may use changes no instruction. -/
theorem anyS (S : Nat) : trans regs (L S) (fun _ => 2) = trans regs (L 0) fun _ => 2 := by funext x; cases x <;> rfl

/-- **lz4's arm64 block decoder is right on Verified Garbage's machine**: from any
state that `FPre` allows it reaches Go's epilogue, no instruction having faulted, and there `FDone` holds. -/
theorem decodeBlock_vg (S : Nat) (v : State) (dst src dict : Addr) (dlen slen klen : Nat) (p : FPre S (call v) dst src dict dlen slen klen) :
    Runs (cpu S) vcode (fun t => FDone S (call v) (call t) dst src dict dlen slen klen) (vcode .L_entry) v := by
  have l : Stack 8 (call v) := ⟨by decide, rfl, rfl, by simp [BitVec.ofNat_add]⟩
  have X := call_fx (avx2 := false) (pfw := false) l p
  have ro : Regs regs (L S) := by
    refine ⟨fun a b r ha hb => ?_, fun a r h => ?_, fun a r h => ?_⟩
    · cases a <;> cases ha <;> cases b <;> first | rfl | cases hb
    · cases a <;> cases h <;> decide
    · cases a <;> first | rfl | cases h
  have e : (world dst src dict dlen slen klen false false).env.size = fun _ => 2 := by unfold world; split <;> rfl
  have r := run (L := L S) ro (code := code) (l := .L_entry) (by rw [e, anyS]; exact all) X (call_args l p) (calls ro X lay_calls rfl) (call_ok (arch := .arm64) p rfl)
  rw [e] at r; unfold vcode; rw [← anyS S]
  exact r.mono fun t ⟨u, q, mr, sp, k1, k2⟩ => call_done (t := call t) l p q mr sp rfl (by simp only [k1, k2])

/-- `FPre` can be met. -/
def exState (d k : Nat) : State where
  gpr := fun _ => 0
  sp := 65536
  mem := exMem 136 d k
  rd := [⟨40960, 6⟩, ⟨BitVec.ofNat 64 d, k⟩, ⟨65672, 72⟩] ++ if d + k = 32768 then [⟨BitVec.ofNat 64 d, k + 8⟩] else []
  wr := [⟨32768, 8⟩, ⟨65544, 104⟩, ⟨65744, 8⟩]
theorem ex_pre : FPre 4096 (call (exState 49152 0)) 32768 40960 49152 8 6 0 := by
  constructor <;> first
    | rfl
    | decide
    | (unfold Call.Apart; decide)
    | (intro a h; revert h; simp only [Region.Contains]; bv_omega)
example : FPre 4096 (call (exState 32767 1)) 32768 40960 32767 8 6 1 := by
  constructor <;> first
    | rfl
    | decide
    | (unfold Call.Apart; decide)
    | (intro a h; revert h; simp only [Region.Contains]; bv_omega)
example : Runs (cpu 4096) vcode (fun t => (call t).word 72 = 8 ∧ bytes t.mem 32768 8 = [97, 98, 99, 98, 99, 98, 99, 98]) (vcode .L_entry) (exState 49152 0) :=
  (decodeBlock_vg 4096 (exState 49152 0) _ _ _ _ _ _ ex_pre).mono fun _ h => ex_done (by decide) h

#print axioms decodeBlock_vg
end Lz4.ARM64.Decode
