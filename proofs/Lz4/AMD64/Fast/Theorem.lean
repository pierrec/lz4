import Lz4.AMD64.Link
import Lz4.Fast.Call
/-! `compressBlockChunk`, proved on Verified Garbage's x86-64 state and instructions. `L` says where the function has its frame, arguments
and results. -/
namespace Lz4.AMD64.Fast
open Lz4.Fast
open VG VG.X86_64
open Lz4.Enc (Inv)

def L : Layout Arg := lay 80 slots
/-- The compressor in Verified Garbage's instructions. `all` says that no step is without them. -/
def vcode : Lab → List (Line VI Cond Lab) := linesOf (trans L size fun _ => false) cc code
theorem all (l : Lab) : (lines (trans L size fun _ => false) cc (code l)).isSome = true := by cases l <;> decide +kernel

/-- **lz4's amd64 `Fast` compressor chunk is right on Verified Garbage's machine**: from any state that `EPre` allows it
returns, no instruction having faulted, and there `EDone` holds. -/
theorem compress_vg (v : State) (dst src tab use : Addr) (dlen slen si stop di anchor : Nat) (p : EPre (call v) dst src tab use dlen slen si stop di anchor) :
    Runs cpu vcode (fun t => EDone (call v) (call t) dst src tab use dlen slen stop) (vcode .L_entry) v := by
  have l : Lay L (call v) := ⟨rfl, fun _ => by simp [L, lay, Layout.q, slots], by decide, fun a => by cases a <;> decide⟩
  exact (run (fun n r h => by cases n <;> first | rfl | cases h) all (call_fx l p) (call_args l p) (fun _ o => by cases (show false = true from o.1)) (compress_ok (arch := .amd64) (call_pre p rfl rfl rfl))).mono
    fun t ⟨u, q, mr, sp, bp⟩ => call_done (t := call t) l p q mr sp rfl (by simp only [bp])

/-- `EPre` can be met. -/
def exState : State where
  gpr := fun | .rsp => 65536 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := exMem 80 0x20
  rd := [⟨40960, 15⟩, ⟨65616, 96⟩]
  wr := [⟨32768, 32⟩, ⟨1048576, 131072⟩, ⟨2097152, 8192⟩, ⟨65536, 64⟩, ⟨65712, 24⟩]
theorem ex_bytes : bytes (exMem 80 0x20) 40960 15 = List.replicate 15 0 := by decide
theorem ex_pre : EPre (call exState) 32768 40960 1048576 2097152 32 15 0 1 0 0 := by
  constructor
  case' toEAt => constructor
  case inv => exact ex_inv (by decide) ex_bytes
  all_goals first
    | rfl
    | decide
    | (intro a h; revert h; simp only [show exState.gpr .rsp = 65536 from rfl, show useLen 2097152 = 8192 from rfl, Region.Contains]; bv_omega)
example : Runs cpu vcode (fun t => ∃ s', resOf (call t) 32768 1048576 2097152 = some s' ∧ Inv (List.replicate 15 0) 32 s' ∧ 1 ≤ s'.si) (vcode .L_entry) exState :=
  (compress_vg exState _ _ _ _ _ _ _ _ _ _ ex_pre).mono fun _ h => ex_done ex_bytes h
/-- So can it with a nil `inUse`. -/
def exNil : State := { exState with mem := exMem 80 0, wr := [⟨32768, 32⟩, ⟨1048576, 131072⟩, ⟨0, 0⟩, ⟨65536, 64⟩, ⟨65712, 24⟩] }
example : EPre (call exNil) 32768 40960 1048576 0 32 15 0 1 0 0 := by
  constructor
  case' toEAt => constructor
  case inv => exact ex_inv_nil (by decide)
  all_goals first
    | rfl
    | decide
    | (intro a h; revert h; simp only [show exNil.gpr .rsp = 65536 from rfl, show useLen 0 = 0 from rfl, Region.Contains]; bv_omega)
#print axioms compress_vg
end Lz4.AMD64.Fast
