import Lz4.AMD64.Link
import Lz4.Decode.Call
/-! `decodeBlock`, proved on Verified Garbage's x86-64 state and instructions. `L` says where the function has its frame, arguments
and results. -/
namespace Lz4.AMD64.Decode
open Lz4.Decode
open VG VG.X86_64

def L (S : Nat) : Layout Arg := lay 0 S
def feat (avx2 pfw : Bool) : Feat → Bool | .avx2 => avx2 | .pfw => pfw
/-- The decoder in Verified Garbage's instructions, on a CPU with these features. `all` says that no step is without them. -/
def vcode (avx2 pfw : Bool) : Lab → List (Line VI Cond Lab) := linesOf (trans (L 0) (fun _ => 2) (feat avx2 pfw)) cc code
theorem all (avx2 pfw : Bool) (l : Lab) : (lines (trans (L 0) (fun _ => 2) (feat avx2 pfw)) cc (code l)).isSome = true := by
  cases avx2 <;> cases pfw <;> cases l <;> decide +kernel
/-- The stack that `memmove` may use changes no instruction. -/
theorem anyS (S : Nat) (f : Feat → Bool) : trans (L S) (fun _ => 2) f = trans (L 0) (fun _ => 2) f := by funext x; cases x <;> rfl

/-- **lz4's amd64 block decoder is right on Verified Garbage's machine**, with or without AVX2 and PREFETCHW: from any
state that `FPre` allows it returns, no instruction having faulted, and there `FDone` holds. -/
theorem decodeBlock_vg (S : Nat) (v : State) (dst src dict : Addr) (dlen slen klen : Nat) (avx2 pfw : Bool)
    (p : FPre S (call v) dst src dict dlen slen klen) :
    Runs (cpu S) (vcode avx2 pfw) (fun t => FDone S (call v) (call t) dst src dict dlen slen klen) (vcode avx2 pfw .L_entry) v := by
  have l : Stack 0 (call v) := ⟨by decide, rfl, rfl, by simp⟩
  have X := call_fx (avx2 := avx2) (pfw := pfw) l p
  have ap : Apart (L S) := fun n r h => by cases n <;> first | rfl | cases h
  have e : (world dst src dict dlen slen klen avx2 pfw).env.size = (fun _ => 2) ∧ (world dst src dict dlen slen klen avx2 pfw).env.feat = feat avx2 pfw := by
    unfold world; split <;> exact ⟨rfl, rfl⟩
  have r := run (L := L S) ap (code := code) (l := .L_entry) (fun l => by rw [e.1, e.2, anyS]; exact all avx2 pfw l) X (call_args l p) (calls ap X lay_calls rfl)
    (call_ok (arch := .amd64) p rfl)
  rw [e.1, e.2] at r; unfold vcode; rw [← anyS S]
  exact r.mono fun t ⟨u, q, mr, sp, bp⟩ => call_done (t := call t) l p q mr sp rfl (by simp only [bp])

/-- `FPre` can be met. -/
def exState (d k : Nat) : State where
  gpr := fun | .rsp => 65536 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := exMem 120 d k
  rd := [⟨40960, 6⟩, ⟨BitVec.ofNat 64 d, k⟩, ⟨65656, 72⟩] ++ if d + k = 32768 then [⟨BitVec.ofNat 64 d, k + 8⟩] else []
  wr := [⟨32768, 8⟩, ⟨65536, 104⟩, ⟨65728, 8⟩]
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
example : Runs (cpu 4096) (vcode true true)
    (fun t => (call t).word 72 = 8 ∧ bytes t.mem 32768 8 = [97, 98, 99, 98, 99, 98, 99, 98]) (vcode true true .L_entry) (exState 49152 0) :=
  (decodeBlock_vg 4096 (exState 49152 0) _ _ _ _ _ _ true true ex_pre).mono fun _ h => ex_done (by decide) h

#print axioms decodeBlock_vg
end Lz4.AMD64.Decode
