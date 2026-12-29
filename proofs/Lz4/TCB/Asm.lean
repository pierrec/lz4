import Lz4.TCB.Seq
import Lz4.TCB.Hash
import Lz4.AMD64.Fast.Theorem
import Lz4.ARM64.Fast.Theorem
import Lz4.AMD64.HC.Theorem
import Lz4.ARM64.HC.Theorem
import Lz4.AMD64.Decode.Theorem
import Lz4.ARM64.Decode.Theorem
import Lz4.AMD64.XXH32.Theorem
import Lz4.ARM64.XXH32.Theorem
import internal.xxh32.xxh32_gen
/-! **Trusted**: that a Go call of an assembly function is a run of its machine code, with Go's values in memory where `Call.lean` says. The
listings, each `vcode`, `XXH32.zero` and `XXH32.update`, are not trusted: check/ compares them with the machine code. -/
open Go2Lean
open VG (Addr)
open Lz4 (Call bytes FPre)

namespace Lz4
/-- A run of `c` from `v` ends in `t`, so `t` is all that is proved of where such a run ends. -/
def EndsIn {S I C L : Type} (M : Cpu S I C) (code : L → List (Line I C L)) (l : L) (v t : S) : Prop := ∀ Q, Runs M code Q (code l) v → Q t

/-- A call of the function on either machine, from after its prologue to its `RET`. -/
inductive Decode.Ran (S : Nat) : Call → Call → Prop
  | amd64 {v t avx2 pfw} : EndsIn (AMD64.Decode.cpu S) (AMD64.Decode.vcode avx2 pfw) .L_entry v t → Ran S (AMD64.Decode.call v) (AMD64.Decode.call t)
  | arm64 {v t} : EndsIn (ARM64.Decode.cpu S) ARM64.Decode.vcode .L_entry v t → Ran S (ARM64.Decode.call v) (ARM64.Decode.call t)
inductive Fast.Ran : Call → Call → Prop
  | amd64 {v t} : EndsIn AMD64.cpu AMD64.Fast.vcode .L_entry v t → Ran (AMD64.call v) (AMD64.call t)
  | arm64 {v t} : EndsIn ARM64.cpu ARM64.Fast.vcode .L_entry v t → Ran (ARM64.call v) (ARM64.call t)
/-- `hcNext16` if `w` is 2, and `hcNext32` if it is 4. -/
inductive HC.Ran : Nat → Call → Call → Prop
  | amd64_16 {v t} : EndsIn AMD64.cpu AMD64.HC.vcode16 .L_entry v t → Ran 2 (AMD64.call v) (AMD64.call t)
  | arm64_16 {v t} : EndsIn ARM64.cpu ARM64.HC.vcode16 .L_entry v t → Ran 2 (ARM64.call v) (ARM64.call t)
  | amd64_32 {v t} : EndsIn AMD64.cpu AMD64.HC.vcode32 .L_entry v t → Ran 4 (AMD64.call v) (AMD64.call t)
  | arm64_32 {v t} : EndsIn ARM64.cpu ARM64.HC.vcode32 .L_entry v t → Ran 4 (ARM64.call v) (ARM64.call t)
inductive XXH32.ZeroRan : Call → Call → Prop
  | amd64 {v t} : EndsIn AMD64.XXH32.cpu AMD64.XXH32.zero .L_entry v t → ZeroRan (AMD64.XXH32.call v) (AMD64.XXH32.call t)
  | arm64 {v t} : EndsIn ARM64.XXH32.cpu ARM64.XXH32.zero .L_entry v t → ZeroRan (ARM64.XXH32.call v) (ARM64.XXH32.call t)
inductive XXH32.Ran : Call → Call → Prop
  | amd64 {v t} : EndsIn AMD64.XXH32.cpu AMD64.XXH32.update .L_entry v t → Ran (AMD64.XXH32.call v) (AMD64.XXH32.call t)
  | arm64 {v t} : EndsIn ARM64.XXH32.cpu ARM64.XXH32.update .L_entry v t → Ran (ARM64.XXH32.call v) (ARM64.XXH32.call t)
end Lz4

namespace internal.lz4block
/-- `decodeBlock` is its machine code. -/
def decodeBlock.IsAsm : Prop := ∀ dst src dict w, dst.data.size + src.data.size + dict.data.size < 281474976710624 → ∃ S v t d s k,
  FPre S v d s k dst.data.size src.data.size dict.data.size ∧ Lz4.Decode.Ran S v t ∧
  bytes v.mem d dst.data.size = Bridge.bytes dst ∧ bytes v.mem s src.data.size = Bridge.bytes src ∧ bytes v.mem k dict.data.size = Bridge.bytes dict ∧
  ∃ dst' src' dict', decodeBlock dst src dict w = .ok ((.ofBitVec (t.word 72), dst', src', dict'), w) ∧
    bytes t.mem d dst.data.size = Bridge.bytes dst' ∧ bytes t.mem s src.data.size = Bridge.bytes src' ∧ bytes t.mem k dict.data.size = Bridge.bytes dict'

/-- `compressBlockChunk` is its machine code. -/
def compressBlockChunk.IsAsm : Prop := ∀ dst src tab inUse si stop di anchor w, dst.data.size + src.data.size < 281474976710624 → tab.data.size = 65536 → (∀ u ∈ inUse, u.data.size = 2048) →
  ∃ v t d s c use, Lz4.Enc.Vars.At v d s c use dst.data.size src.data.size ∧ Lz4.Fast.Ran v t ∧
    Lz4.Enc.vars v.mem d s c use dst.data.size src.data.size = Bridge.vars dst src (some tab) inUse ∧
    v.word 64 = si.toBitVec ∧ v.word 72 = stop.toBitVec ∧ v.word 80 = di.toBitVec ∧ v.word 88 = anchor.toBitVec ∧
    ∃ dst' src' tab' inUse', compressBlockChunk dst src (some tab) inUse si stop di anchor w =
        .ok ((.ofBitVec (t.word 96), .ofBitVec (t.word 104), .ofBitVec (t.word 112), dst', src', some tab', inUse'), w) ∧
      Lz4.Enc.vars t.mem d s c use dst.data.size src.data.size = Bridge.vars dst' src' (some tab') inUse'

/-- `hcNext16` is its machine code. Its callers give it pointers to the first elements of `src` and `seqs`, and the two tables of
one `hcTables`. With `//lean:reads src`, its result does not say what `src` is after the call. So this says what the call returns only if `src`
is as it was, which `hcNext16.contract` proves. -/
def hcNext16.IsAsm : Prop := ∀ src hash chain seqs start si low sn longest depth room w, hash.data.size = 65536 → chain.data.size = 65536 →
  0 < src.data.size → src.data.size ≤ 2147483647 → 0 < seqs.data.size → seqs.data.size ≤ 64 →
  ∃ v u s h q, Lz4.Hc.Vars.At 2 v s h q src.data.size seqs.data.size ∧ Lz4.HC.Ran 2 v u ∧
    Lz4.Hc.vars 2 v.mem s h (h + BitVec.ofNat 64 (2 * 65536)) q src.data.size seqs.data.size = HcGo.vars src (some hash) (some chain) (seqs.data.toList.map triple) ∧
    v.word 32 = start.toBitVec ∧ v.word 40 = si.toBitVec ∧ v.word 48 = low.toBitVec ∧ v.word 56 = sn.toBitVec ∧
    v.word 64 = longest.toBitVec ∧ v.word 72 = depth.toBitVec ∧ v.word 80 = room.toBitVec ∧
    ∃ src' hash' chain' seqs', (src' = src → hcNext16 src (some hash) (some chain) seqs start si low sn longest depth room w =
        .ok ((.ofBitVec (u.word 88), .ofBitVec (u.word 96), some hash', some chain', seqs'), w)) ∧
      Lz4.Hc.vars 2 u.mem s h (h + BitVec.ofNat 64 (2 * 65536)) q src.data.size seqs.data.size = HcGo.vars src' (some hash') (some chain') (seqs'.data.toList.map triple)

/-- `hcNext32` is its machine code. Its callers give it the same as `hcNext16`. -/
def hcNext32.IsAsm : Prop := ∀ src hash chain seqs start si low sn longest depth room w, hash.data.size = 65536 → chain.data.size = 65536 →
  0 < src.data.size → src.data.size ≤ 2147483647 → 0 < seqs.data.size → seqs.data.size ≤ 64 →
  ∃ v u s h q, Lz4.Hc.Vars.At 4 v s h q src.data.size seqs.data.size ∧ Lz4.HC.Ran 4 v u ∧
    Lz4.Hc.vars 4 v.mem s h (h + BitVec.ofNat 64 (4 * 65536)) q src.data.size seqs.data.size = HcGo.vars src (some hash) (some chain) (seqs.data.toList.map triple) ∧
    v.word 32 = start.toBitVec ∧ v.word 40 = si.toBitVec ∧ v.word 48 = low.toBitVec ∧ v.word 56 = sn.toBitVec ∧
    v.word 64 = longest.toBitVec ∧ v.word 72 = depth.toBitVec ∧ v.word 80 = room.toBitVec ∧
    ∃ src' hash' chain' seqs', (src' = src → hcNext32 src (some hash) (some chain) seqs start si low sn longest depth room w =
        .ok ((.ofBitVec (u.word 88), .ofBitVec (u.word 96), some hash', some chain', seqs'), w)) ∧
      Lz4.Hc.vars 4 u.mem s h (h + BitVec.ofNat 64 (4 * 65536)) q src.data.size seqs.data.size = HcGo.vars src' (some hash') (some chain') (seqs'.data.toList.map triple)
end internal.lz4block

namespace internal.xxh32
/-- `ChecksumZero` is its machine code. `input` is apart from the result. As for `update`, this says what the call returns only if `input` is as it
was, which `ChecksumZero.contract` proves. -/
def ChecksumZero.IsAsm : Prop := ∀ input w, input.data.size < 281474976710656 →
  ∃ c t p, Lz4.XXH32.Zero.At c p input.data.size ∧ Lz4.XXH32.ZeroRan c t ∧ VG.Region.Disjoint ⟨p, input.data.size⟩ ⟨c.fp 24, 4⟩ ∧
    bytes c.mem p input.data.size = Bridge.bytes input ∧
    (bytes t.mem p input.data.size = bytes c.mem p input.data.size → ChecksumZero input w = .ok (.ofBitVec (t.mem.readW (t.fp 24) 32), w))

/-- `update` is its machine code. `v` is apart from `buf` and `input`. With `//lean:reads`, its result does not say what those two are after the
call. So this says what the call returns only if they are as they were, which `update.contract` proves. -/
def update.IsAsm : Prop := ∀ v buf input w, v.data.size = 4 → (∀ b ∈ buf, b.data.size = 16) → input.data.size < 281474976710656 →
  ∃ c t a b p, Lz4.XXH32.Update.At c a b p input.data.size ∧ Lz4.XXH32.Ran c t ∧
    VG.Region.Disjoint ⟨b, Lz4.XXH32.bufLen b⟩ ⟨a, 16⟩ ∧ VG.Region.Disjoint ⟨p, input.data.size⟩ ⟨a, 16⟩ ∧
    Lz4.nums 4 c.mem a 4 = Bridge.nums32 v ∧ bytes c.mem b (Lz4.XXH32.bufLen b) = buf.elim [] Bridge.bytes ∧ bytes c.mem p input.data.size = Bridge.bytes input ∧
    ∃ v', Lz4.nums 4 t.mem a 4 = Bridge.nums32 v' ∧
      (bytes t.mem b (Lz4.XXH32.bufLen b) = bytes c.mem b (Lz4.XXH32.bufLen b) → bytes t.mem p input.data.size = bytes c.mem p input.data.size →
        update (some v) buf input w = .ok (some v', w))
end internal.xxh32
