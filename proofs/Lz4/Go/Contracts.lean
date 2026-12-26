import Lz4.Go.Call
import Lz4.Go.HCNext
import Lz4.TCB.Asm
/-! # The contracts of the assembly's Go declarations

go2lean assumes the contract of a function marked `//lean:trusted`. Here each such contract is proved, from the `_vg` theorems and what
`TCB/Asm.lean` has in its place: that a Go call of the function is a run of its machine code. So nobody has to compare what the Go comments
ask for and promise with what is proved of the assembly. -/
open Go2Lean Std.WP
open VG (Addr)
open Lz4 (Call bytes FPre)

namespace internal.lz4block
set_option maxHeartbeats 400000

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
  | amd64 n => exact n _ ((Lz4.AMD64.Decode.decodeBlock_vg _ _ _ _ _ _ _ _ _ _ p).mono fun _ => Lz4.decoded p (by simp [Call.Frame]))
  | arm64 n => exact n _ ((Lz4.ARM64.Decode.decodeBlock_vg _ _ _ _ _ _ _ _ p).mono fun _ => Lz4.decoded p (by
      have := p.sphi; simp only [Call.Frame, List.mem_singleton, forall_eq]; dsimp only at this ⊢; bv_omega))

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
  | amd64 n => exact n _ ((Lz4.AMD64.Fast.compress_vg _ _ _ _ _ _ _ _ _ _ _ (ok.pre at_.eat lt sp)).mono fun _ => Lz4.Enc.vars_chunk at_.eat ok lt sp (by simp [Call.Frame]))
  | arm64 n => exact n _ ((Lz4.ARM64.Fast.compress_vg _ _ _ _ _ _ _ _ _ _ _ (ok.pre at_.eat lt sp)).mono fun _ => Lz4.Enc.vars_chunk at_.eat ok lt sp (by simp [Call.Frame]))

set_option hygiene false in
/-- The proofs for `hcNext16` and `hcNext32`, whose tables have entries of `n` bytes, up to what a run of the code does. -/
macro "hc_contract" n:num : tactic => `(tactic| (
  refine fun src hash chain seqs start si low sn longest depth room => io_triple fun ⟨⟨⟨tab, ch, e1, e2, z1, z2⟩, ok⟩, r⟩ w => ?_
  subst e1 e2
  have L : (Bridge.bytes src).length = src.data.size := Bridge.bytes_len src
  have m := ok.max; have m' := ok.sn'; have s0 := ok.si'; have s1 := ok.st; have s2 := ok.start0; have r1 := ok.r1
  simp only [HcGo.vars, L, List.length_map, Array.length_toList] at m m' r1
  obtain ⟨v, u, s, k, q, at_, ran, e1, a1, a2, a3, a4, a5, a6, a7, src', tab', ch', seqs', e, f1⟩ := h src tab ch seqs start si low sn longest depth room w z1 z2
    (by omega) (by split at m <;> omega) (by omega) (Int.ofNat_le.1 r)
  have b0 : start.toInt = (v.word 32).toInt := by rw [a1]; rfl
  have b1 : si.toInt = (v.word 40).toInt := by rw [a2]; rfl
  have b2 : low.toInt = (v.word 48).toInt := by rw [a3]; rfl
  have b3 : sn.toInt = (v.word 56).toInt := by rw [a4]; rfl
  have b4 : longest.toInt = (v.word 64).toInt := by rw [a5]; rfl
  have b5 : depth.toInt = (v.word 72).toInt := by rw [a6]; rfl
  have b6 : room.toInt = (v.word 80).toInt := by rw [a7]; rfl
  have ok : (HcGo.vars src (some tab) (some ch) (seqs.data.toList.map triple)).Ok $n _ _ _ _ _ _ _ := ok
  rw [b0, b1, b2, b3, b4, b5, b6, ← e1] at ok
  suffices N : (HcGo.vars src (some tab) (some ch) (seqs.data.toList.map triple)).Next (HcGo.vars src' (some tab') (some ch') (seqs'.data.toList.map triple))
      si.toInt low.toInt sn.toInt longest.toInt (u.word 88).toInt (u.word 96).toInt by
    obtain rfl : src' = src := Bridge.bytes_inj N.1
    exact ⟨_, e rfl, ⟨tab', ch', rfl, rfl, by simpa [HcGo.vars, z1] using N.hash, by simpa [HcGo.vars, z2] using N.chain⟩, N⟩
  rw [← e1, ← f1, b1, b2, b3, b4]))

theorem hcNext16.contract (h : hcNext16.IsAsm) : hcNext16.spec := by
  hc_contract 2
  cases ran with
  | amd64_16 n => exact n _ ((Lz4.AMD64.HC.hcNext16_vg _ _ _ _ _ _ _ _ _ _ _ _ _ (ok.pre at_.hat)).mono fun _ => Lz4.Hc.vars_next at_.hat ok (by simp [Call.Frame]))
  | arm64_16 n => exact n _ ((Lz4.ARM64.HC.hcNext16_vg _ _ _ _ _ _ _ _ _ _ _ _ _ (ok.pre at_.hat)).mono fun _ => Lz4.Hc.vars_next at_.hat ok (by simp [Call.Frame]))

theorem hcNext32.contract (h : hcNext32.IsAsm) : hcNext32.spec := by
  hc_contract 4
  cases ran with
  | amd64_32 n => exact n _ ((Lz4.AMD64.HC.hcNext32_vg _ _ _ _ _ _ _ _ _ _ _ _ _ (ok.pre at_.hat)).mono fun _ => Lz4.Hc.vars_next at_.hat ok (by simp [Call.Frame]))
  | arm64_32 n => exact n _ ((Lz4.ARM64.HC.hcNext32_vg _ _ _ _ _ _ _ _ _ _ _ _ _ (ok.pre at_.hat)).mono fun _ => Lz4.Hc.vars_next at_.hat ok (by simp [Call.Frame]))

end internal.lz4block
