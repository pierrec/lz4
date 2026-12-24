import Lz4.AMD64.Link
import Lz4.HC.Call
/-! `hcNext16` and `hcNext32`, proved on Verified Garbage's x86-64 state and instructions. `L` says where the function has its frame, arguments
and results. -/
namespace Lz4.AMD64.HC
open Lz4.HC
open VG VG.X86_64

def L : Layout Arg := lay 80 slots
/-- The two in Verified Garbage's instructions. `all16` and `all32` say that no step is without them. -/
def vcode16 : Lab → List (Line VI Cond Lab) := linesOf (trans L (fun _ => 2) fun _ => false) cc code16
def vcode32 : Lab → List (Line VI Cond Lab) := linesOf (trans L (fun _ => 4) fun _ => false) cc code32
theorem all16 (l : Lab) : (lines (trans L (fun _ => 2) fun _ => false) cc (code16 l)).isSome = true := by cases l <;> decide +kernel
theorem all32 (l : Lab) : (lines (trans L (fun _ => 4) fun _ => false) cc (code32 l)).isSome = true := by cases l <;> decide +kernel

/-- Both, for the code `C` that is proved on the machine. -/
theorem hc_vg {w : Nat} (hw : w = 2 ∨ w = 4) {C : Lab → List Ln} (all : ∀ l, (lines (trans L (fun _ => w) fun _ => false) cc (C l)).isSome = true)
    (small : ∀ {W : World} {src s}, W.w = w → Pre W src s → Runs (machine W.env) C (Post W src) (C .L_entry) s)
    (v : State) (src hash chain seqs : Addr) (slen start si low sn longest depth room : Nat) (p : HPre w (call v) src hash chain seqs slen start si low sn longest depth room) :
    Runs cpu (linesOf (trans L (fun _ => w) fun _ => false) cc C) (fun t => HDone w (call v) (call t) src hash chain seqs slen si low sn longest room) (linesOf (trans L (fun _ => w) fun _ => false) cc C .L_entry) v := by
  have l : Lay L (call v) := ⟨rfl, fun _ => by simp [L, lay, Layout.q, slots], by decide, fun a => by cases a <;> decide⟩
  exact (run (fun n r h => by cases n <;> first | rfl | cases h) all (call_fx hw l p) (call_args hw l p) (fun _ o => by cases (show false = true from o.1)) (keep (fun _ _ => id) (small rfl (call_pre hw p rfl rfl rfl)))).mono
    fun t ⟨u, ⟨q, hm⟩, mr, sp, bp⟩ => call_done (t := call t) hw l p q mr hm sp rfl (by simp only [bp])

/-- **lz4's amd64 `hcNext16` is right on Verified Garbage's machine**: from any state that `HPre` allows it returns, no
instruction having faulted, and there `HDone` holds. -/
theorem hcNext16_vg (v : State) (src hash chain seqs : Addr) (slen start si low sn longest depth room : Nat) (p : HPre 2 (call v) src hash chain seqs slen start si low sn longest depth room) :
    Runs cpu vcode16 (fun t => HDone 2 (call v) (call t) src hash chain seqs slen si low sn longest room) (vcode16 .L_entry) v :=
  hc_vg (.inl rfl) all16 (fun hw p => hcNext_ok (arch := .amd64) (.inl ⟨rfl, hw⟩) p) v src hash chain seqs slen start si low sn longest depth room p
/-- **The same for `hcNext32`.** -/
theorem hcNext32_vg (v : State) (src hash chain seqs : Addr) (slen start si low sn longest depth room : Nat) (p : HPre 4 (call v) src hash chain seqs slen start si low sn longest depth room) :
    Runs cpu vcode32 (fun t => HDone 4 (call v) (call t) src hash chain seqs slen si low sn longest room) (vcode32 .L_entry) v :=
  hc_vg (.inr rfl) all32 (fun hw p => hcNext_ok (arch := .amd64) (.inr ⟨rfl, hw⟩) p) v src hash chain seqs slen start si low sn longest depth room p

/-- `HPre` can be met. -/
def exState (w : Nat) : State where
  gpr := fun | .rsp => 65536 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := exMem 80
  rd := [⟨40960, 15⟩, ⟨65616, 88⟩]
  wr := [⟨1048576, w * 65536⟩, ⟨2097152, w * 65536⟩, ⟨3145728, 12⟩, ⟨65536, 64⟩, ⟨65704, 16⟩]
theorem ex_pre {w : Nat} (hw : w = 2 ∨ w = 4) : HPre w (call (exState w)) 40960 1048576 2097152 3145728 15 0 0 0 1 3 1 1 := by
  constructor
  case' toHAt => constructor
  case tabs => exact ex_tabs (by decide) hw
  all_goals rcases hw with rfl | rfl
  all_goals first
    | rfl
    | decide
    | (intro a h; revert h; simp only [show (exState 2).gpr .rsp = 65536 from rfl, show (exState 4).gpr .rsp = 65536 from rfl, Region.Contains]; bv_omega)
#print axioms ex_pre
#print axioms hcNext16_vg
#print axioms hcNext32_vg
end Lz4.AMD64.HC
