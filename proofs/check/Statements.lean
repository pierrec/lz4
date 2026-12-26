import Lz4.Go.Block
import Lz4.Go.HCBlock
import Lz4.Go.Contracts
/-! What the proofs prove, in full, for check.py. Lean compares each statement here with what the theorem states, so nothing can change
the one without the other. -/
open Lz4 VG

/-- Fails unless the theorem states what follows the colon, and rests only on Lean's three standard axioms and those after `given`. It asks
Lean's environment, because a proof could print anything. -/
syntax "proved " ident " : " term (" given " ident,+)? : command
open Lean Elab Command Term Meta in
elab_rules : command
  | `(proved $t : $s $[given $ts,*]?) => liftTermElabM do
    let t ← realizeGlobalConstNoOverload t
    let ts ← (ts.elim #[] (·.getElems)).mapM (realizeGlobalConstNoOverload ·)
    let s ← elabType s
    synthesizeSyntheticMVarsNoPostponing
    let says := (← getConstInfo t).type
    unless ← isDefEq (← instantiateMVars s) says do throwError "{t} states something else: {says}"
    for a in ← collectAxioms t do
      unless (#[``propext, ``Classical.choice, ``Quot.sound] ++ ts).contains a do throwError "{t} rests on {a}"
    IO.println s!"proved: {t}{if ts.isEmpty then "" else ", given "}{", ".intercalate (ts.toList.map toString)}"

/-! ### The assembly, on Verified Garbage's machines -/
section
open AMD64 X86_64
proved Decode.decodeBlock_vg : ∀ S v dst src dict dlen slen klen avx2 pfw, FPre S (Decode.call v) dst src dict dlen slen klen →
  Runs (Decode.cpu S) (Decode.vcode avx2 pfw) (fun t => FDone S (Decode.call v) (Decode.call t) dst src dict dlen slen klen) (Decode.vcode avx2 pfw .L_entry) v
proved Fast.compress_vg : ∀ v dst src tab use dlen slen si stop di anchor, EPre (call v) dst src tab use dlen slen si stop di anchor →
  Runs cpu Fast.vcode (fun t => EDone (call v) (call t) dst src tab use dlen slen stop) (Fast.vcode .L_entry) v
proved HC.hcNext16_vg : ∀ v src hash chain seqs slen start si low sn longest depth room,
  HPre 2 (call v) src hash chain seqs slen start si low sn longest depth room →
  Runs cpu HC.vcode16 (fun t => HDone 2 (call v) (call t) src hash chain seqs slen si low sn longest room) (HC.vcode16 .L_entry) v
proved HC.hcNext32_vg : ∀ v src hash chain seqs slen start si low sn longest depth room,
  HPre 4 (call v) src hash chain seqs slen start si low sn longest depth room →
  Runs cpu HC.vcode32 (fun t => HDone 4 (call v) (call t) src hash chain seqs slen si low sn longest room) (HC.vcode32 .L_entry) v
end
section
open ARM64 AArch64
proved Decode.decodeBlock_vg : ∀ S v dst src dict dlen slen klen, FPre S (Decode.call v) dst src dict dlen slen klen →
  Runs (Decode.cpu S) Decode.vcode (fun t => FDone S (Decode.call v) (Decode.call t) dst src dict dlen slen klen) (Decode.vcode .L_entry) v
proved Fast.compress_vg : ∀ v dst src tab use dlen slen si stop di anchor, EPre (call v) dst src tab use dlen slen si stop di anchor →
  Runs cpu Fast.vcode (fun t => EDone (call v) (call t) dst src tab use dlen slen stop) (Fast.vcode .L_entry) v
proved HC.hcNext16_vg : ∀ v src hash chain seqs slen start si low sn longest depth room,
  HPre 2 (call v) src hash chain seqs slen start si low sn longest depth room →
  Runs cpu HC.vcode16 (fun t => HDone 2 (call v) (call t) src hash chain seqs slen si low sn longest room) (HC.vcode16 .L_entry) v
proved HC.hcNext32_vg : ∀ v src hash chain seqs slen start si low sn longest depth room,
  HPre 4 (call v) src hash chain seqs slen start si low sn longest depth room →
  Runs cpu HC.vcode32 (fun t => HDone 4 (call v) (call t) src hash chain seqs slen si low sn longest room) (HC.vcode32 .L_entry) v
end

/-! ### The Go code -/
open internal.lz4block
proved decodeBlock.contract : decodeBlock.IsAsm → decodeBlock.spec
proved compressBlockChunk.contract : compressBlockChunk.IsAsm → compressBlockChunk.spec
proved hcNext16.contract : hcNext16.IsAsm → hcNext16.spec
proved hcNext32.contract : hcNext32.IsAsm → hcNext32.spec
proved UncompressBlock.correct : UncompressBlock.spec given decodeBlock.trusted
proved Compressor.CompressBlock.correct : Compressor.CompressBlock.spec given compressBlockChunk.trusted
proved CompressorHC.CompressBlock.correct : CompressorHC.CompressBlock.spec given hcNext16.trusted, hcNext32.trusted
proved Enc.Valid.decode : ∀ src block, Enc.Valid src block → ∀ cap, src.length ≤ cap → Block.decode [] cap block = some src
