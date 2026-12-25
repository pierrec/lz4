import Lz4.Go.Asm
import Lz4.Go.HCNext
/-! # The contracts of the assembly's Go declarations

go2lean assumes the contract of a function marked `//lean:trusted`. Here each such contract is proved, from the theorems of `Asm.lean` and
what is **trusted** in its place: that a Go call of the function is a run of its machine code (`decodeBlock.IsAsm`,
`compressBlockChunk.IsAsm`, `search16.IsAsm` and `search32.IsAsm`), with Go's values in memory where `Contract.lean` and `Call.lean` say. So nobody
has to compare what the Go comments ask for and promise with what is proved of the assembly. -/
open Go2Lean Std.WP
open VG (Addr)
open Lz4 (Call bytes FPre)

namespace Lz4
/-- **Trusted**: a run of `c` from `v` ends in `t`, so `t` is all that is proved of where such a run ends. -/
def EndsIn {S I C L : Type} (M : Cpu S I C) (code : L → List (Line I C L)) (l : L) (v t : S) : Prop := ∀ Q, Runs M code Q (code l) v → Q t

/-- **Trusted**: a call of the function on either machine, from after its prologue to its `RET`. -/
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
end Lz4

namespace internal.lz4block
set_option maxHeartbeats 400000

/-- **Trusted**: `decodeBlock` is its machine code. -/
def decodeBlock.IsAsm : Prop := ∀ dst src dict w, dst.data.size + src.data.size + dict.data.size < 281474976710624 → ∃ S v t d s k,
  FPre S v d s k dst.data.size src.data.size dict.data.size ∧ Lz4.Decode.Ran S v t ∧
  bytes v.mem d dst.data.size = Bridge.bytes dst ∧ bytes v.mem s src.data.size = Bridge.bytes src ∧ bytes v.mem k dict.data.size = Bridge.bytes dict ∧
  ∃ dst' src' dict', decodeBlock dst src dict w = .ok ((.ofBitVec (t.word 72), dst', src', dict'), w) ∧
    bytes t.mem d dst.data.size = Bridge.bytes dst' ∧ bytes t.mem s src.data.size = Bridge.bytes src' ∧ bytes t.mem k dict.data.size = Bridge.bytes dict'

/-- **Trusted**: `compressBlockChunk` is its machine code. -/
def compressBlockChunk.IsAsm : Prop := ∀ dst src tab inUse si stop di anchor w, dst.data.size + src.data.size < 281474976710624 → tab.data.size = 65536 → (∀ u ∈ inUse, u.data.size = 2048) →
  ∃ v t d s c use, Lz4.Enc.Vars.At v d s c use dst.data.size src.data.size ∧ Lz4.Fast.Ran v t ∧
    Lz4.Enc.vars v.mem d s c use dst.data.size src.data.size = Bridge.vars dst src (some tab) inUse ∧
    v.word 64 = si.toBitVec ∧ v.word 72 = stop.toBitVec ∧ v.word 80 = di.toBitVec ∧ v.word 88 = anchor.toBitVec ∧
    ∃ dst' src' tab' inUse', compressBlockChunk dst src (some tab) inUse si stop di anchor w =
        .ok ((.ofBitVec (t.word 96), .ofBitVec (t.word 104), .ofBitVec (t.word 112), dst', src', some tab', inUse'), w) ∧
      Lz4.Enc.vars t.mem d s c use dst.data.size src.data.size = Bridge.vars dst' src' (some tab') inUse'

/-- **Trusted**: `search16`, which calls `hcNext16` with pointers to the first elements of its slices, is its machine code. Its callers give it
the two tables of one `hcTables`. -/
def search16.IsAsm : Prop := ∀ src hash chain seqs start si low sn longest depth room w, hash.data.size = 65536 → chain.data.size = 65536 →
  0 < src.data.size → src.data.size ≤ 2147483647 → 0 < seqs.data.size → seqs.data.size ≤ 64 →
  ∃ v u s h q, Lz4.Hc.Vars.At 2 v s h q src.data.size seqs.data.size ∧ Lz4.HC.Ran 2 v u ∧
    Lz4.Hc.vars 2 v.mem s h (h + BitVec.ofNat 64 (2 * 65536)) q src.data.size seqs.data.size = HcGo.vars src (some hash) (some chain) (seqs.data.toList.map triple) ∧
    v.word 32 = start.toBitVec ∧ v.word 40 = si.toBitVec ∧ v.word 48 = low.toBitVec ∧ v.word 56 = sn.toBitVec ∧
    v.word 64 = longest.toBitVec ∧ v.word 72 = depth.toBitVec ∧ v.word 80 = room.toBitVec ∧
    ∃ src' hash' chain' seqs', search16 src (some hash) (some chain) seqs start si low sn longest depth room w =
        .ok ((.ofBitVec (u.word 88), .ofBitVec (u.word 96), src', some hash', some chain', seqs'), w) ∧
      Lz4.Hc.vars 2 u.mem s h (h + BitVec.ofNat 64 (2 * 65536)) q src.data.size seqs.data.size = HcGo.vars src' (some hash') (some chain') (seqs'.data.toList.map triple)

/-- **Trusted**: `search32`, which calls `hcNext32` with pointers to the first elements of its slices, is its machine code. Its callers give it
the two tables of one `hcTables`. -/
def search32.IsAsm : Prop := ∀ src hash chain seqs start si low sn longest depth room w, hash.data.size = 65536 → chain.data.size = 65536 →
  0 < src.data.size → src.data.size ≤ 2147483647 → 0 < seqs.data.size → seqs.data.size ≤ 64 →
  ∃ v u s h q, Lz4.Hc.Vars.At 4 v s h q src.data.size seqs.data.size ∧ Lz4.HC.Ran 4 v u ∧
    Lz4.Hc.vars 4 v.mem s h (h + BitVec.ofNat 64 (4 * 65536)) q src.data.size seqs.data.size = HcGo.vars src (some hash) (some chain) (seqs.data.toList.map triple) ∧
    v.word 32 = start.toBitVec ∧ v.word 40 = si.toBitVec ∧ v.word 48 = low.toBitVec ∧ v.word 56 = sn.toBitVec ∧
    v.word 64 = longest.toBitVec ∧ v.word 72 = depth.toBitVec ∧ v.word 80 = room.toBitVec ∧
    ∃ src' hash' chain' seqs', search32 src (some hash) (some chain) seqs start si low sn longest depth room w =
        .ok ((.ofBitVec (u.word 88), .ofBitVec (u.word 96), src', some hash', some chain', seqs'), w) ∧
      Lz4.Hc.vars 4 u.mem s h (h + BitVec.ofNat 64 (4 * 65536)) q src.data.size seqs.data.size = HcGo.vars src' (some hash') (some chain') (seqs'.data.toList.map triple)

theorem io_triple {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop} (h : P → ∀ w, ∃ r, x w = .ok (r, w) ∧ Q r) : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄ := by
  refine Triple.intro fun w p => ?_
  obtain ⟨r, e, q⟩ := h p w
  rw [StateT.wp_apply_eq]
  exact (Go2Lean.Std.triple_of fun _ => ⟨_, e, q⟩ : ⦃ True ⦄ x.run w ⦃ fun p => Q p.1 ⦄).le_wp trivial

theorem decodeBlock.contract (h : decodeBlock.IsAsm) : decodeBlock.spec := by
  refine fun dst src dict => io_triple fun r w => ?_
  obtain ⟨S, v, t, d, s, k, p, ran, e1, e2, e3, dst', src', dict', e, f1, f2, f3⟩ := h dst src dict w (Int.ofNat_lt.1 r)
  refine ⟨_, e, ?_⟩
  show Lz4.Block.Decoded _ _ _ _ _ _ (t.word 72).toInt
  rw [← e1, ← e2, ← e3, ← f1, ← f2, ← f3]
  cases ran with
  | amd64 n => exact n _ (Lz4.AMD64.Decode.decodeBlock_go _ _ _ _ _ _ _ _ _ _ p)
  | arm64 n => exact n _ (Lz4.ARM64.Decode.decodeBlock_go _ _ _ _ _ _ _ _ p)

theorem compressBlockChunk.contract (h : compressBlockChunk.IsAsm) : compressBlockChunk.spec := by
  refine fun dst src table inUse si stop di anchor => io_triple fun ⟨⟨⟨⟨hn, ok⟩, lt⟩, sp⟩, r⟩ w => ?_
  obtain ⟨tab, rfl⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨v, t, d, s, c, use, at_, ran, e1, a1, a2, a3, a4, dst', src', tab', inUse', e, f1⟩ := h dst src tab inUse si stop di anchor w (Int.ofNat_lt.1 r)
    (by simpa [Bridge.vars, Bridge.nums16] using ok.table) (fun u hu => by have := ok.inUse (Bridge.nums32 u) (by simpa [Bridge.vars] using ⟨u, hu, rfl⟩); simpa [Bridge.nums32] using this)
  refine ⟨_, e, Option.some_ne_none _, ?_⟩
  have b1 : si.toInt = (v.word 64).toInt := by rw [a1]; rfl
  have b2 : stop.toInt = (v.word 72).toInt := by rw [a2]; rfl
  have b3 : di.toInt = (v.word 80).toInt := by rw [a3]; rfl
  have b4 : anchor.toInt = (v.word 88).toInt := by rw [a4]; rfl
  have sp : stop.toInt + 14 ≤ src.data.size := sp
  rw [b1, b3, b4, ← e1] at ok; rw [b1, b2] at lt; rw [b2] at sp
  show (Bridge.vars dst src (some tab) inUse).Chunk (Bridge.vars dst' src' (some tab') inUse') stop.toInt (t.word 96).toInt (t.word 104).toInt (t.word 112).toInt
  rw [← e1, ← f1, b2]
  cases ran with
  | amd64 n => exact n _ (Lz4.AMD64.Fast.compress_go _ _ _ _ _ _ _ at_ ok lt sp)
  | arm64 n => exact n _ (Lz4.ARM64.Fast.compress_go _ _ _ _ _ _ _ at_ ok lt sp)

theorem search16.contract (h : search16.IsAsm) : search16.spec := by
  refine fun src hash chain seqs start si low sn longest depth room => io_triple fun ⟨⟨⟨tab, ch, e1, e2, z1, z2⟩, ok⟩, r⟩ w => ?_
  subst e1 e2
  have L : (Bridge.bytes src).length = src.data.size := Bridge.bytes_len src
  have m := ok.max; have m' := ok.sn'; have s0 := ok.si'; have s1 := ok.st; have s2 := ok.start0; have r1 := ok.r1
  simp only [HcGo.vars, L, List.length_map, Array.length_toList] at m m' r1
  obtain ⟨v, u, s, k, q, at_, ran, e1, a1, a2, a3, a4, a5, a6, a7, src', tab', ch', seqs', e, f1⟩ := h src tab ch seqs start si low sn longest depth room w z1 z2
    (by omega) (by split at m <;> omega) (by omega) (Int.ofNat_le.1 r)
  refine ⟨_, e, ?_⟩
  have b0 : start.toInt = (v.word 32).toInt := by rw [a1]; rfl
  have b1 : si.toInt = (v.word 40).toInt := by rw [a2]; rfl
  have b2 : low.toInt = (v.word 48).toInt := by rw [a3]; rfl
  have b3 : sn.toInt = (v.word 56).toInt := by rw [a4]; rfl
  have b4 : longest.toInt = (v.word 64).toInt := by rw [a5]; rfl
  have b5 : depth.toInt = (v.word 72).toInt := by rw [a6]; rfl
  have b6 : room.toInt = (v.word 80).toInt := by rw [a7]; rfl
  have ok : (HcGo.vars src (some tab) (some ch) (seqs.data.toList.map triple)).Ok 2 _ _ _ _ _ _ _ := ok
  rw [b0, b1, b2, b3, b4, b5, b6, ← e1] at ok
  have N : (HcGo.vars src (some tab) (some ch) (seqs.data.toList.map triple)).Next (HcGo.vars src' (some tab') (some ch') (seqs'.data.toList.map triple))
      si.toInt low.toInt sn.toInt longest.toInt (u.word 88).toInt (u.word 96).toInt := by
    rw [← e1, ← f1, b1, b2, b3, b4]
    cases ran with
    | amd64_16 n => exact n _ (Lz4.AMD64.HC.hcNext16_go _ _ _ _ _ _ at_ ok)
    | arm64_16 n => exact n _ (Lz4.ARM64.HC.hcNext16_go _ _ _ _ _ _ at_ ok)
  exact ⟨⟨tab', ch', rfl, rfl, by simpa [HcGo.vars, z1] using N.hash, by simpa [HcGo.vars, z2] using N.chain⟩, N⟩

theorem search32.contract (h : search32.IsAsm) : search32.spec := by
  refine fun src hash chain seqs start si low sn longest depth room => io_triple fun ⟨⟨⟨tab, ch, e1, e2, z1, z2⟩, ok⟩, r⟩ w => ?_
  subst e1 e2
  have L : (Bridge.bytes src).length = src.data.size := Bridge.bytes_len src
  have m := ok.max; have m' := ok.sn'; have s0 := ok.si'; have s1 := ok.st; have s2 := ok.start0; have r1 := ok.r1
  simp only [HcGo.vars, L, List.length_map, Array.length_toList] at m m' r1
  obtain ⟨v, u, s, k, q, at_, ran, e1, a1, a2, a3, a4, a5, a6, a7, src', tab', ch', seqs', e, f1⟩ := h src tab ch seqs start si low sn longest depth room w z1 z2
    (by omega) (by split at m <;> omega) (by omega) (Int.ofNat_le.1 r)
  refine ⟨_, e, ?_⟩
  have b0 : start.toInt = (v.word 32).toInt := by rw [a1]; rfl
  have b1 : si.toInt = (v.word 40).toInt := by rw [a2]; rfl
  have b2 : low.toInt = (v.word 48).toInt := by rw [a3]; rfl
  have b3 : sn.toInt = (v.word 56).toInt := by rw [a4]; rfl
  have b4 : longest.toInt = (v.word 64).toInt := by rw [a5]; rfl
  have b5 : depth.toInt = (v.word 72).toInt := by rw [a6]; rfl
  have b6 : room.toInt = (v.word 80).toInt := by rw [a7]; rfl
  have ok : (HcGo.vars src (some tab) (some ch) (seqs.data.toList.map triple)).Ok 4 _ _ _ _ _ _ _ := ok
  rw [b0, b1, b2, b3, b4, b5, b6, ← e1] at ok
  have N : (HcGo.vars src (some tab) (some ch) (seqs.data.toList.map triple)).Next (HcGo.vars src' (some tab') (some ch') (seqs'.data.toList.map triple))
      si.toInt low.toInt sn.toInt longest.toInt (u.word 88).toInt (u.word 96).toInt := by
    rw [← e1, ← f1, b1, b2, b3, b4]
    cases ran with
    | amd64_32 n => exact n _ (Lz4.AMD64.HC.hcNext32_go _ _ _ _ _ _ at_ ok)
    | arm64_32 n => exact n _ (Lz4.ARM64.HC.hcNext32_go _ _ _ _ _ _ at_ ok)
  exact ⟨⟨tab', ch', rfl, rfl, by simpa [HcGo.vars, z1] using N.hash, by simpa [HcGo.vars, z2] using N.chain⟩, N⟩

end internal.lz4block

#print axioms internal.lz4block.decodeBlock.contract
#print axioms internal.lz4block.compressBlockChunk.contract
#print axioms internal.lz4block.search16.contract
#print axioms internal.lz4block.search32.contract
