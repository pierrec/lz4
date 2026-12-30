import Lz4.Go.Block
import Lz4.Go.HCBlock
import Lz4.Go.DictFast
import Lz4.Go.HCDict
import Lz4.Go.DictBoth
import Lz4.Go.FastGoLoop
import Lz4.Go.HCGoLoop
import Lz4.Go.DecodeGo
import Lz4.Go.Hash
import Lz4.Go.HashGo
import Lz4.Go.Reader
import Lz4.Go.Header
import Lz4.Go.Writer
import Lz4.Go.Contracts
import Lz4.Frame
import Lz4.Upstream
import Lz4.AMD64.XXH32.Theorem
import Lz4.ARM64.XXH32.Theorem
/-! What the proofs prove, in full, for check.py. Lean compares each statement here with what the theorem states, so nothing can change
the one without the other. This file has `open` and no `namespace`, so that a name which a proof file defines again is ambiguous here: in a
`namespace`, Lean would take the new one for both. -/
open Lz4 VG

section
open Lean
/-- What a definition or theorem uses: in its type, its value, and the constructors of an inductive type. -/
def uses (c : ConstantInfo) : Array Name := c.type.getUsedConstants ++ match c with
  | .defnInfo v => v.value.getUsedConstants
  | .thmInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .inductInfo v => v.ctors.toArray
  | _ => #[]
/-- Every axiom that `t` rests on. Lean 4.30 to 4.37 have a `collectAxioms` that can miss one in the type of an imported structure's field:
https://github.com/leanprover/lean4/issues/15226. -/
def axiomsOf (t : Name) : CoreM (Array Name) := do
  let mut todo := #[t]
  let mut seen := NameHashSet.empty.insert t
  let mut found := #[]
  repeat
    let some c := todo.back? | break
    todo := todo.pop
    let info ← getConstInfo c
    if info matches .axiomInfo _ then found := found.push c
    for u in uses info do
      unless seen.contains u do
        seen := seen.insert u
        todo := todo.push u
  return found
end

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
    for a in ← axiomsOf t do
      unless (#[``propext, ``Classical.choice, ``Quot.sound] ++ ts).contains a do throwError "{t} rests on {a}"
    IO.println s!"proved: {t}{if ts.isEmpty then "" else ", given "}{", ".intercalate (ts.toList.map toString)}"

/-- Short forms of terms that only proofs use. No trusted file may have one. -/
def short : List Lean.Name := [`Lz4.termW64, `Lz4.Fast.termLz, `Lz4.Fast.termFx_, `Lz4.Fast.«termFk_,_», `Lz4.Fast.termEn_, `Lz4.Decode.termWcx,
  `Lz4.Decode.Dec.termDy_, `internal.lz4block.«term⟪_⟫»]
/-- lz4's own specification, which check.py fetches at a fixed commit. -/
def spec : List Lean.Name := [`Lz4.Basic, `Lz4.Block]
/-- What module `i` adds to `x`. -/
def entries {α β σ : Type} (env : Lean.Environment) (i : Nat) (x : Lean.ScopedEnvExtension α β σ) : Array α :=
  (x.ext.getModuleEntries env i).map fun | .global a => a | .scoped _ a => a

/-- Fails unless every definition of ours that these say something with is in `Lz4/TCB`, or for the Go code in `contract_lean.go`, so that no
other file can change what they mean. It goes from each definition to all that it uses, but for proofs, the bodies of Go functions, what is
fetched at a fixed commit, and the names after `but for`. Lean writes some things out in full, which leaves no name to find: a coercion, a
notation, a macro and an `export`. So it also fails if a file of proofs has one that could change how a trusted file reads. This is for
mistakes. It cannot stop someone who wants to deceive it, because it runs with the proofs imported. -/
syntax "trusted " ident,+ " but " "for " ident,+ : command
open Lean Elab Command Term in
elab_rules : command
  | `(trusted $ts,* but for $ss,*) => liftTermElabM do
    let env ← getEnv
    let stops ← ss.getElems.mapM (realizeGlobalConstNoOverload ·)
    let mut todo := (← ts.getElems.mapM (realizeGlobalConstNoOverload ·)).toList
    let mut seen : NameSet := {}
    let mut bad := #[]
    repeat
      let c :: rest := todo | break
      todo := rest
      if seen.contains c || stops.contains c then continue
      seen := seen.insert c
      let info ← getConstInfo c
      if info matches .thmInfo _ then continue
      if let .ctorInfo v := info then if stops.contains v.induct then continue
      let some i := env.getModuleIdxFor? c | throwError "{c} is of no module"
      let m := env.header.moduleNames[i]!
      if [`Init, `Std, `Lean, `Go2Lean, `VerifiedGarbage].contains m.getRoot || spec.contains m then continue
      if [`internal.lz4block.lz4block_gen, `internal.lz4errors.lz4errors_gen, `internal.xxh32.xxh32_gen, `internal.lz4stream.lz4stream_gen].contains m then
        -- go2lean's comment says which file the Go is in.
        let doc := (← findDocString? env c).getD ""
        let has (t : String) : Bool := (doc.splitOn t).length > 1
        if (has "_lean.go:" || has "`//lean:def`" || has "`var ") && !has "(contract_lean.go:" then bad := bad.push m!"{c}, in the Go code"; continue
        -- A `spec` beside it in the model says that it is a Go function. One from another file says nothing.
        if env.getModuleIdxFor? (c ++ `spec) == some i then todo := info.type.getUsedConstants.toList ++ todo; continue
      else unless (`Lz4.TCB).isPrefixOf m do bad := bad.push m!"{c}, in {m}"; continue
      todo := (uses info).toList ++ todo
    let proofs (m : Name) := (`Lz4).isPrefixOf m && !(`Lz4.TCB).isPrefixOf m && !spec.contains m
    for m in env.header.moduleNames, d in env.header.moduleData, i in [0:env.header.moduleNames.size] do
      unless proofs m do continue
      for (e, xs) in d.entries do if e == ``Lean.aliasExtension && !xs.isEmpty then bad := bad.push m!"an `export`, in {m}"
      for e in entries env i Meta.instanceExtension do
        let some c := e.globalName? | continue
        let cls := (← getConstInfo c).type.getForallBody.getAppFn.constName
        unless [``SizeOf, ``DecidableEq].contains cls do bad := bad.push m!"an instance of {cls}, in {m}"
      for e in entries env i Parser.parserExtension do
        if let .parser cat n .. := e then
          unless cat == `tactic || short.contains n do bad := bad.push m!"new syntax {n}, in {m}"
      -- Proofs may add a case to a tactic of each other.
      for e in entries env i macroAttribute.ext do
        unless (env.getModuleIdxFor? e.key).any (proofs env.header.moduleNames[·]!) do bad := bad.push m!"a macro for {e.key}, in {m}"
    unless bad.isEmpty do throwError "trusted, but not in Lz4/TCB or contract_lean.go: {MessageData.joinSep bad.toList "; "}"
    IO.println s!"trusted: all in Lz4/TCB and contract_lean.go"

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
proved XXH32.ChecksumZero_vg : ∀ v p n, XXH32.Zero.At (XXH32.call v) p n →
  Runs XXH32.cpu XXH32.zero (fun t => XXH32.Zero.Done (XXH32.call v) (XXH32.call t) p n) (XXH32.zero .L_entry) v
proved XXH32.update_vg : ∀ v a buf p n, XXH32.Update.At (XXH32.call v) a buf p n →
  Runs XXH32.cpu XXH32.update (fun t => XXH32.Update.Done (XXH32.call v) (XXH32.call t) a buf p n) (XXH32.update .L_entry) v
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
proved XXH32.ChecksumZero_vg : ∀ v p n, XXH32.Zero.At (XXH32.call v) p n →
  Runs XXH32.cpu XXH32.zero (fun t => XXH32.Zero.Done (XXH32.call v) (XXH32.call t) p n) (XXH32.zero .L_entry) v
proved XXH32.update_vg : ∀ v a buf p n, XXH32.Update.At (XXH32.call v) a buf p n →
  Runs XXH32.cpu XXH32.update (fun t => XXH32.Update.Done (XXH32.call v) (XXH32.call t) a buf p n) (XXH32.update .L_entry) v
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
proved Compressor.CompressBlockWithDict.correct : Compressor.CompressBlockWithDict.spec given compressBlockChunk.trusted
proved CompressorHC.CompressBlockWithDict.correct : CompressorHC.CompressBlockWithDict.spec given hcNext16.trusted, hcNext32.trusted
proved DictCompressor.CompressBlock.correct : DictCompressor.CompressBlock.spec given compressBlockChunk.trusted, hcNext16.trusted, hcNext32.trusted
-- Where there is no assembly, this is in place of compressBlockCore. check.py compares what the two promise.
proved compressBlockCoreGo.correct : compressBlockCoreGo.spec
-- And this is in place of next, which calls the assembly for HC. check.py compares these two as well.
proved hcTables.nextOther.correct : hcTables.nextOther.spec
-- And this is in place of decodeBlock, the decoder in assembly.
proved decodeBlockGo.correct : decodeBlockGo.spec
-- The zero values are what these ask for.
proved Compressor.zero : ready (some {}) ∧ readyDict (some {})
proved CompressorHC.zero : readyHC (some {}) ∧ readyDictHC (some {})
proved DictCompressor.zero : readyBoth (some {})
section
open internal.xxh32
proved ChecksumZero.contract : ChecksumZero.IsAsm → ChecksumZero.spec
proved update.contract : update.IsAsm → update.spec
-- They keep the same contracts where they call the Go code in place of the assembly, as `xxh32zero_other.go` has it.
proved checksumZeroGo.correct : checksumZeroGo.spec
proved ChecksumZero.goContract : (∀ input w, ChecksumZero input w = (checksumZeroGo input).map (·, w)) → ChecksumZero.spec
proved update.goContract : (∀ v buf input w, update v buf input w = (updateGo v buf input).map (·, w)) → update.spec
proved XXHZero.Reset.correct : XXHZero.Reset.spec
proved XXHZero.Write.correct : XXHZero.Write.spec given update.trusted
proved XXHZero.Sum32.correct : XXHZero.Sum32.spec
proved XXHZero.Sum.correct : XXHZero.Sum.spec
-- The zero value of an XXHZero needs no Reset.
proved XXHZero.zero : fresh (some {})
end
proved Enc.Valid.decode : ∀ dict src block, Enc.Valid dict src block → ∀ cap, src.length ≤ cap → Block.decode dict cap block = some src
-- A compressor may use only the end of a dictionary.
proved Enc.Valid.longer : ∀ dict src block, Enc.Valid dict src block → ∀ before, Enc.Valid (before ++ dict) src block

/-! ### The format
A block has one reading, and it is what `Block.decode` gives. A file has one too. -/
proved Fmt.Block.unique : ∀ dict block o1 o2, Fmt.Block dict block o1 → Fmt.Block dict block o2 → o1 = o2
proved Fmt.valid_accepted : ∀ dict cap block out, Fmt.Block dict block out → out.length ≤ cap → Block.decode dict cap block = some out
-- lz4's own specification, `decodeBlock`, agrees. Its strict decoder reads all that a compressor here may write.
proved Upstream.valid_strict : ∀ (dict src block : ByteArray) cap, src.size ≤ cap →
  Enc.Valid (Upstream.list dict.data) (Upstream.list src.data) (Upstream.list block.data) → decodeBlock strictestConfig dict (some cap) block = .ok src.data
-- The decoder here reads all that the strict one does.
proved Upstream.strict_decode : ∀ (dict block : ByteArray) cap out, decodeBlock strictestConfig dict (some cap) block = .ok out →
  Block.decode (Upstream.list dict.data) cap (Upstream.list block.data) = some (Upstream.list out)
-- Without the rules for the end of a block, it reads exactly what `Fmt.Block` allows.
proved Upstream.anyEnd_iff : ∀ (dict block : ByteArray) cap out, decodeBlock Upstream.anyEnd dict (some cap) block = .ok out ↔
  out.size ≤ cap ∧ Fmt.Block (Upstream.list dict.data) (Upstream.list block.data) (Upstream.list out)
proved Fmt.File.unique : ∀ dict file o1 o2, Fmt.File dict file o1 → Fmt.File dict file o2 → o1 = o2
-- There are such files. lz4's own library reads the first frame of this one as the same 15 bytes.
proved Fmt.File.example : Fmt.File [9] [
    0x04, 0x22, 0x4D, 0x18, 0x5C, 0x40, 15, 0, 0, 0, 0, 0, 0, 0, 0x7B,
    3, 0, 0, 0x80, 97, 98, 99, 0xFF, 0x53, 0xD1, 0x32,
    9, 0, 0, 0, 0x03, 3, 0, 0x50, 100, 101, 102, 103, 104, 0x1F, 0x7F, 0x71, 0x52,
    0, 0, 0, 0, 0x47, 0xC0, 0xBD, 0x2E,
    0x53, 0x2A, 0x4D, 0x18, 2, 0, 0, 0, 1, 2,
    0x02, 0x21, 0x4C, 0x18, 4, 0, 0, 0, 0x30, 97, 98, 99]
    [97, 98, 99, 97, 98, 99, 97, 98, 99, 97, 100, 101, 102, 103, 104, 97, 98, 99]
-- This one has what the format does not have and `Fmt.File` allows. Go's `Reader` reads it so.
proved Fmt.File.legacy_example : Fmt.File [] [0x50, 0x2A, 0x4D, 0x18, 1, 0, 0, 0, 9, 0x02, 0x21, 0x4C, 0x18, 6, 0, 0, 0, 0x31, 97, 98, 99, 2, 0,
    0x02, 0x21, 0x4C, 0x18, 2, 0, 0, 0x80, 100, 101, 0, 0, 0, 0x80, 10, 0, 0, 0] [97, 98, 99, 98, 99, 98, 99, 98, 100, 101]
proved Fmt.Clear.file : ∀ dict file out, Fmt.Clear dict file out → Fmt.File dict file out
-- xxHash-32 of "abc", and of 26 bytes, which has a stripe of 16.
example : Fmt.xxh32 [97, 98, 99] = 0x32D153FF := by decide
example : Fmt.xxh32 ((List.range 26).map fun i => .ofNat 8 (97 + i)) = 0x63A14D5F := by decide +kernel

/-! ### `Reader`
`Reads dict p [] file out` is that `Reader`, with this dictionary, reads all of `file` without an error and returns `out`. The `parser` may
have read other files before, as after a `Reset`. No output has 2^64 bytes. -/
section
open internal.lz4stream
proved Reads.clear : ∀ dict file out p, Reads dict p [] file out → p.next = 0 → out.length < 2 ^ 64 → Fmt.Clear dict file out given internal.xxh32.ChecksumZero.trusted
proved Reads.of_clear : ∀ dict file out p, Fmt.Clear dict file out → p.next = 0 → Reads dict p [] file out given internal.xxh32.ChecksumZero.trusted
end

/-! ### The header that `Writer` writes
If the fields of `fd` are those of the descriptor `d`, `header` writes `d.header`, and returns its length. No header is longer than 19 bytes. -/
section
open internal.lz4stream
open Fmt (le)
proved FrameDescriptor.header.correct : ∀ (fd : FrameDescriptor) (d : Fmt.Desc) b w, le 2 fd.flags.toNat = [Fmt.b d.flg, Fmt.b (16 * d.maxCode)] →
  (∀ n ∈ d.size, n = fd.contentSize.toNat) → (∀ n ∈ d.dictID, n = fd.dictID.toNat) → 19 ≤ b.data.size →
  ∃ n c b' u, FrameDescriptor.header (some fd) b false w = .ok ((n, some { fd with checksum := c }, b'), u) ∧ n.toInt = d.header.length ∧
    b'.data.size = b.data.size ∧ (Bridge.bytes b').take d.header.length = d.header given internal.xxh32.ChecksumZero.trusted
proved FrameDescriptor.header.legacy : ∀ fd b w, 4 ≤ b.data.size →
  ∃ b' u, FrameDescriptor.header (some fd) b true w = .ok ((4, some fd, b'), u) ∧ b'.data.size = b.data.size ∧ (Bridge.bytes b').take 4 = le 4 0x184C2102
end

/-! ### `Writer`
`Writes legacy dict src file` is that `Writer`, with this dictionary and any other options but the `CCompat` levels, writes `file` for the
input `src`, in one frame, up to a `Close` with no error. `CompressingReader` does too. `Reader` keeps the last 64 KiB of its dictionary.
`Reads` leaves out its check of a dictionary ID. -/
section
open internal.lz4stream
proved Writes.clear : ∀ legacy dict src file, Writes legacy dict src file → src.length < 2 ^ 64 → Fmt.Clear (Bridge.bytes dict) file src
  given internal.xxh32.ChecksumZero.trusted, compressBlockChunk.trusted, hcNext16.trusted, hcNext32.trusted
proved Writes.reads : ∀ legacy dict src file out p, Writes legacy dict src file → src.length < 2 ^ 64 → p.next = 0 → out.length < 2 ^ 64 →
  (Reads ((Bridge.bytes dict).drop (dict.data.size - 65536)) p [] file out ↔ out = src)
  given internal.xxh32.ChecksumZero.trusted, compressBlockChunk.trusted, hcNext16.trusted, hcNext32.trusted
-- What the options set, and that they leave the other fields and flags as they were.
proved FrameDescriptor.SetSize.sets : ∀ fd n,
  FrameDescriptor.SetSize (some fd) n = .ok (some { fd with contentSize := n, flags := fd.flags &&& ~~~8 ||| if n = 0 then 0 else 8 })
proved FrameDescriptor.SetDictID.sets : ∀ fd id,
  FrameDescriptor.SetDictID (some fd) id = .ok (some { fd with dictID := id, flags := fd.flags &&& ~~~1 ||| if id = 0 then 0 else 1 })
proved FrameDescriptor.SetBlockChecksum.sets : ∀ fd v,
  FrameDescriptor.SetBlockChecksum (some fd) v = .ok (some { fd with flags := fd.flags &&& ~~~16 ||| if v then 16 else 0 })
proved FrameDescriptor.SetContentChecksum.sets : ∀ fd v,
  FrameDescriptor.SetContentChecksum (some fd) v = .ok (some { fd with flags := fd.flags &&& ~~~4 ||| if v then 4 else 0 })
proved FrameDescriptor.SetBlockSize.sets : ∀ fd size legacy (i : UInt16),
  (size, i) ∈ [(65536, 4), (262144, 5), (1048576, 6), (4194304, 7)] ∨ legacy = true ∧ size = 8388608 ∧ i = 3 →
  FrameDescriptor.SetBlockSize (some fd) size legacy = .ok (none, some { fd with flags := fd.flags &&& ~~~(0x7000 : UInt16) ||| i <<< 12 })
proved FrameDescriptor.SetBlockSize.rejects : ∀ fd size legacy, size ∉ [65536, 262144, 1048576, 4194304] → ¬(legacy = true ∧ size = 8388608) →
  ∃ e, FrameDescriptor.SetBlockSize (some fd) size legacy = .ok (some e, some fd)
-- There is such a file for every input.
proved Writes.total : ∀ legacy dict src, (legacy = true → dict.data.size = 0) → ∃ file, Writes legacy dict src file
  given internal.xxh32.ChecksumZero.trusted, compressBlockChunk.trusted, hcNext16.trusted, hcNext32.trusted
end

/-! ### What has to be trusted -/
-- check.py compares the listings, which are the names after `but for`, with the machine code.
trusted Upstream.list, Upstream.anyEnd, decodeBlock.IsAsm, compressBlockChunk.IsAsm, hcNext16.IsAsm, hcNext32.IsAsm, UncompressBlock.spec, Compressor.CompressBlock.spec,
  CompressorHC.CompressBlock.spec, Compressor.CompressBlockWithDict.spec, CompressorHC.CompressBlockWithDict.spec, DictCompressor.CompressBlock.spec,
  Enc.Valid, Block.decode, Fmt.Block, Fmt.File, Fmt.Clear, Bridge.bytes, internal.lz4stream.Reads, internal.lz4stream.Writes, Call.Keeps, XXH32.Zero.At, XXH32.Zero.Done, XXH32.Update.At, XXH32.Update.Done, internal.xxh32.update.IsAsm,
  internal.xxh32.ChecksumZero.IsAsm, internal.xxh32.ChecksumZero.spec, internal.xxh32.checksumZeroGo.spec, internal.xxh32.update.spec, internal.xxh32.updateGo.spec,
  internal.xxh32.XXHZero.Reset.spec, internal.xxh32.XXHZero.Write.spec, internal.xxh32.XXHZero.Sum32.spec, internal.xxh32.XXHZero.Sum.spec,
  internal.xxh32.fresh, AMD64.XXH32.cpu, AMD64.XXH32.call, ARM64.XXH32.cpu, ARM64.XXH32.call
  but for AMD64.Decode.vcode, ARM64.Decode.vcode, Decode.Lab, AMD64.Fast.vcode, ARM64.Fast.vcode, Fast.Lab,
    AMD64.HC.vcode16, AMD64.HC.vcode32, ARM64.HC.vcode16, ARM64.HC.vcode32, HC.Lab,
    AMD64.XXH32.zero, ARM64.XXH32.zero, AMD64.XXH32.update, ARM64.XXH32.update, AMD64.XXH32.ZLab, ARM64.XXH32.ZLab, AMD64.XXH32.ULab, ARM64.XXH32.ULab
-- No `spec` says that a call leaves all other memory as it was, so this is that the first theorems do.
example {S v t dst src dict dlen slen klen} (h : FDone S v t dst src dict dlen slen klen) : v.Keeps S t := h.keeps
example {v t dst src tab use dlen slen stop} (h : EDone v t dst src tab use dlen slen stop) : v.Keeps 0 t := h.keeps
example {w v t src hash chain seqs slen si low sn longest room} (h : HDone w v t src hash chain seqs slen si low sn longest room) : v.Keeps 0 t := h.keeps
