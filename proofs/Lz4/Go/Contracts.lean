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

namespace internal.xxh32
open Lz4.XXH32 (lanesAt)
open Fmt.XXH32 (lanesOf)
/-- `v` in memory, as an array of numbers and as lanes. -/
theorem lanes_nums {m : VG.Mem} {a : Addr} {v : Slice UInt32} (h : Lz4.nums 4 m a 4 = Bridge.nums32 v) : v.data.size = 4 ∧ lanesAt m a = lanesOf (v.data.toList.map (·.toBitVec)) := by
  have z : v.data.size = 4 := by simpa [Lz4.nums, Bridge.nums32] using (congrArg List.length h).symm
  have at_ (i : Nat) (hi : i < 4) : m.readW (a + BitVec.ofNat 64 (4 * i)) 32 = (v.data.toList.map (·.toBitVec)).getD i 0 := by
    have := congrArg (·[i]?) h
    simp only [Lz4.nums, Bridge.nums32, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_eq_getElem (show i < v.data.toList.length by simpa [z] using hi),
      Option.some.injEq] at this
    apply BitVec.eq_of_toNat_eq
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show i < v.data.toList.length by simpa [z] using hi), Option.map_some, Option.getD_some]
    refine Eq.trans ?_ this
    simp [VG.Mem.readW]
  refine ⟨z, ?_⟩
  have h0 := at_ 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  unfold lanesAt lanesOf; rw [h0, ← at_ 1 (by omega), ← at_ 2 (by omega), ← at_ 3 (by omega)]; rfl
/-- What a call may not write is as it was. -/
theorem kept {c t : Call} {r a : VG.Addr} {n m : Nat} (k : c.Keeps 0 t) (w : c.wr = [⟨a, m⟩]) (d : VG.Region.Disjoint ⟨r, n⟩ ⟨a, m⟩) (l : n < 2 ^ 64) :
    bytes t.mem r n = bytes c.mem r n := by
  refine List.map_congr_left fun i hi => k.mem _ ?_ (by unfold Call.Below; omega)
  have hi := List.mem_range.1 hi
  rw [w]; intro q hq; rw [List.mem_singleton.1 hq]
  exact d _ (by show (r + BitVec.ofNat 64 i - r).toNat + 1 ≤ n; bv_omega)
theorem ChecksumZero.contract (h : ChecksumZero.IsAsm) : ChecksumZero.spec := by
  refine fun input => internal.lz4block.io_triple fun r w => ?_
  have r : input.data.size < 281474976710656 := Int.ofNat_lt.1 r
  obtain ⟨c, t, p, at_, ran, d, e1, e⟩ := h input w r
  have D : Lz4.XXH32.Zero.Done c t p input.data.size := by
    cases ran with
    | amd64 n => exact n _ (Lz4.AMD64.XXH32.ChecksumZero_vg _ _ _ at_)
    | arm64 n => exact n _ (Lz4.ARM64.XXH32.ChecksumZero_vg _ _ _ at_)
  refine ⟨_, e (kept D.keeps at_.wr d (by omega)), ?_⟩
  have := D.ret
  rw [e1] at this; exact this
theorem update.contract (h : update.IsAsm) : update.spec := by
  refine fun v buf input => internal.lz4block.io_triple fun ⟨⟨hn, z, zb⟩, r⟩ w => ?_
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hn
  have r : input.data.size < 281474976710656 := Int.ofNat_lt.1 r
  obtain ⟨c, t, a, b, p, at_, ran, d1, d2, e1, e2, e3, v', f, e⟩ := h v buf input w z zb r
  have D : Lz4.XXH32.Update.Done c t a b p input.data.size := by
    cases ran with
    | amd64 n => exact n _ (Lz4.AMD64.XXH32.update_vg _ _ _ _ _ at_)
    | arm64 n => exact n _ (Lz4.ARM64.XXH32.update_vg _ _ _ _ _ at_)
  refine ⟨_, e (kept D.keeps at_.wr d1 (by unfold Lz4.XXH32.bufLen; split <;> omega)) (kept D.keeps at_.wr d2 (by omega)), Option.some_ne_none _, (lanes_nums f).1, ?_⟩
  have := D.ret
  rw [(lanes_nums e1).2, (lanes_nums f).2, e2, e3] at this; exact this
end internal.xxh32
