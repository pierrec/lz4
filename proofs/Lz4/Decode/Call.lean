import Lz4.Memory
import Lz4.Decode.DecAll
/-! From what `Contract.lean` says that `decodeBlock` is given to what the proof on the machine needs, and from what that proof gives
to what `Contract.lean` promises. The same for both architectures but for `g`. -/
namespace Lz4.Decode
open VG (Mem Addr Region InRegions)

/-- FP is 120 above SP on amd64. On arm64, where `g` is 8, the frame starts at SP+8 and FP is 136 above SP. -/
structure Stack (g : Nat) (v : Call) : Prop where
  g8 : g ≤ 8
  up : v.up = 120 + 2 * g
  gap : v.gap = g
  fr : v.frame = [⟨BitVec.ofNat 64 (v.sp.toNat + g), 104⟩]
/-- Where the function has its frame, arguments and result, above SP + `g`. -/
def lay (g S : Nat) : Layout Arg := ⟨120 + g, slots, Arg.off, 72, 8, g, S⟩
variable {v t : Call} {dst src dict : Addr} {g S dlen slen klen : Nat} {avx2 pfw : Bool} {arch : Arch}

/-- If `dst` comes right after `dict`, then to the machine `dict` is output, and there is no other. -/
def world (dst src dict : Addr) (dlen slen klen : Nat) (avx2 pfw : Bool) : World :=
  if dict.toNat + klen = dst.toNat then ⟨dict.toNat, dst.toNat, dst.toNat + dlen, src.toNat, src.toNat + slen, dict.toNat, dict.toNat, avx2, pfw⟩
  else ⟨dst.toNat, dst.toNat, dst.toNat + dlen, src.toNat, src.toNat + slen, dict.toNat, dict.toNat + klen, avx2, pfw⟩
/-- The output that the machine starts from. -/
def before (m : Mem) (dst dict : Addr) (klen : Nat) : List VG.Byte := if dict.toNat + klen = dst.toNat then bytes m dict klen else []
/-- What is the same in both cases. -/
theorem world_eq (m : Mem) : let W := world dst src dict dlen slen klen avx2 pfw
    W.org = dst.toNat ∧ W.hi = dst.toNat + dlen ∧ W.slo = src.toNat ∧ W.shi = src.toNat + slen ∧ W.lo + (before m dst dict klen).length = dst.toNat := by
  unfold world before; split <;> simp_all [bytes_length]

theorem lay_calls : (lay g S).Calls :=
  ⟨rfl, rfl, rfl, fun n hn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by show 24 ≤ 8 * List.idxOf _ slots; decide⟩⟩
theorem hid_iff {W : World} {F a : Nat} : Hid (lay g S) W.env F a ↔
    (F ≤ a ∧ a < F + 104) ∨ (F + (192 + g) ≤ a ∧ a < F + (200 + g)) ∨ (F - 2 * g - S ≤ a ∧ a < F - 2 * g) := by
  unfold Hid; rw [show (lay g S).q = 104 from rfl]; dsimp only [lay, World.env]; omega

/-! ### The spec, if `dict` is output -/
section
open Lz4.Block
variable {d : List VG.Byte}
theorem copyMatch_out (off n : Nat) (out : List VG.Byte) : Block.copyMatch [] off n (d ++ out) = d ++ Block.copyMatch d off n out := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => simp only [Block.copyMatch, List.nil_append, List.append_assoc]; exact ih _
theorem sequence_out (cap : Nat) (s out : List VG.Byte) :
    sequence [] (d.length + cap) s (d ++ out) = (sequence d cap s out).map fun (r, o) => (r, d ++ o) := by
  cases s with
  | nil => rfl
  | cons t s =>
    rw [Dec.sequence_eq, Dec.sequence_eq]
    cases length (t.toNat / 16) s with
    | none => rfl
    | some x =>
      obtain ⟨n, r⟩ := x
      simp only [Option.bind_some, Dec.afterLit, List.length_append]
      by_cases h : n > r.length ∨ out.length + n > cap
      · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
      rw [ite_eq_right (by omega), ite_eq_right h, List.append_assoc]
      generalize out ++ r.take n = out
      unfold Dec.afterMatch
      match r.drop n with
      | [] => rfl
      | [_] => rfl
      | lo :: hi :: r =>
        dsimp only [Dec.afterOff]
        cases length (t.toNat % 16) r with
        | none => rfl
        | some x =>
          obtain ⟨n, r⟩ := x
          simp only [Option.bind_some, Dec.afterLen, List.length_append, List.length_nil]
          generalize lo.toNat + 256 * hi.toNat = off
          by_cases h : off = 0 ∨ off > d.length + out.length ∨ out.length + (n + 4) > cap
          · rw [ite_eq_left (by omega), ite_eq_left h]; rfl
          · rw [ite_eq_right (by omega), ite_eq_right h, copyMatch_out]; rfl
theorem sequences_out (cap n : Nat) (s out : List VG.Byte) :
    sequences [] (d.length + cap) n s (d ++ out) = (sequences d cap n s out).map (d ++ ·) := by
  induction n generalizing s out with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons t s =>
      simp only [sequences, sequence_out]
      cases sequence d cap (t :: s) out with
      | none => rfl
      | some x => exact ih _ _
end

/-! ### Before -/
theorem call_fx (l : Stack g v) (p : FPre S v dst src dict dlen slen klen) :
    Fx (lay g S) (world dst src dict dlen slen klen avx2 pfw).env (v.sp.toNat + g) v.rd v.wr := by
  obtain ⟨g8, up, gap, fr⟩ := l
  obtain ⟨rd, wr, _, _, _, _, _, _, dhi, shi, khi, sphi, splo, low, apS, apK, stD, stS, stK⟩ := p
  simp only [Call.Apart, up, gap] at stD stS stK sphi splo
  have f0 := fp_eq (v := v) (off := 0) (by omega); have f72 := fp_eq (v := v) (off := 72) (by omega)
  rw [up] at f0 f72
  have self (x : Addr) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨by show 104 ≤ 120 + g; omega, fun a => by have := a.off_le; show a.off + 8 ≤ 72; omega⟩, fun _ => .inl rfl, ?_, fun _ => by show 0 + 2 * 0 < 9223372036854775808; decide,
    by show 0 + 0 < 9223372036854775808; decide, fun n w o => ?_, fun n w o => ?_, ?_, ?_, fun _ => ?_,
    fun _ h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0), .inl (Nat.le_refl 0), fun _ => .inl (Nat.zero_le _), fun h => absurd h (Nat.lt_irrefl 0),
    fun h => absurd h (Nat.lt_irrefl 0)⟩
  · dsimp only [lay]; omega
  · unfold world at o; split at o <;> rename_i c <;> dsimp only [World.env, Rd] at o <;>
      refine ⟨by omega, fun A e => ?_, fun j hj => by rw [hid_iff]; omega⟩
    · have one (o1 : dict.toNat ≤ n) (o2 : n + w ≤ dst.toNat + dlen) : InRegions (v.rd ++ v.wr) A w :=
        in_appl (in_reg (b := dict.toNat) (l := klen + dlen) (by rw [rd, self, ite_eq_left c]; simp) e o1 (by omega) (by omega))
      rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
      · exact one o1 o2
      · exact in_appl (in_reg (b := src.toNat) (l := slen) (by rw [rd, self]; simp) e o1 o2 (by omega))
      · exact one o1 (by omega)
    · rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
      · exact in_app (in_reg (b := dst.toNat) (l := dlen) (by rw [wr, self]; simp) e o1 o2 (by omega))
      · exact in_appl (in_reg (b := src.toNat) (l := slen) (by rw [rd, self]; simp) e o1 o2 (by omega))
      · exact in_appl (in_reg (b := dict.toNat) (l := klen) (by rw [rd, self]; simp) e o1 o2 (by omega))
  · obtain ⟨o1, o2⟩ : dst.toNat ≤ n ∧ n + w ≤ dst.toNat + dlen := by
      have ⟨w1, w2, _⟩ := world_eq (dst := dst) (src := src) (dict := dict) (dlen := dlen) (slen := slen) (klen := klen) (avx2 := avx2) (pfw := pfw) v.mem
      rw [← w2, ← w1]; exact o
    exact ⟨by omega, fun A e => in_reg (b := dst.toNat) (l := dlen) (by rw [wr, self]; simp) e o1 o2 (by omega),
      fun j hj => ⟨by rw [hid_iff]; omega, by dsimp only [lay]; omega⟩⟩
  · dsimp only [lay]; rw [show v.sp.toNat + g + (120 + g) = v.sp.toNat + (120 + 2 * g) + 0 by omega, f0, rd]; simp
  · dsimp only [lay]; rw [show v.sp.toNat + g + (120 + g) + 72 = v.sp.toNat + (120 + 2 * g) + 72 by omega, f72, wr]; simp
  · rw [show (lay g S).q = 104 from rfl, wr, fr]; simp

/-- The arguments. -/
theorem call_args (l : Stack g v) (p : FPre S v dst src dict dlen slen klen) (a : Arg) :
    le (mm v.mem) (v.sp.toNat + g + (lay g S).p + (lay g S).off a) 8 = (world dst src dict dlen slen klen avx2 pfw).env.arg a := by
  have := l.up; have := a.off_le; have := p.sphi; have := p.dhi; have := p.shi; have := p.khi
  dsimp only [lay, World.env]
  rw [show v.sp.toNat + g + (120 + g) + a.off = v.sp.toNat + v.up + a.off by omega, ← word_at (by omega)]
  unfold world; split <;> cases a <;> simp only [Arg.off, World.arg]
  all_goals first
    | rw [p.a0]
    | rw [p.a24]
    | rw [p.a48]
    | (rw [p.a8, BitVec.toNat_ofNat]; omega)
    | (rw [p.a32, BitVec.toNat_ofNat]; omega)
    | (rw [p.a56, BitVec.toNat_ofNat]; omega)

/-- What the machine does for the call. -/
theorem call_ok (p : FPre S v dst src dict dlen slen klen) {s : St} (hm : s.m = mm v.mem) :
    At arch (world dst src dict dlen slen klen avx2 pfw)
      (Dec.Post (world dst src dict dlen slen klen avx2 pfw) (mm v.mem)
        ((Block.decode (bytes v.mem dict klen) dlen (bytes v.mem src slen)).map (before v.mem dst dict klen ++ ·))) .L_entry s := by
  have ⟨_, _, _, _, _, _, _, _, dhi, shi, khi, _, _, low, apS, apK, _, _, _⟩ := p
  have hs : Dec.Src ⟨0, 0, 0, src.toNat, src.toNat + slen, 0, 0, avx2, pfw⟩ s.m src.toNat (bytes v.mem src slen) :=
    ⟨Nat.le_refl _, by rw [bytes_length], fun i hi => by rw [bytes_length] at hi; rw [bytes_getD hi, hm]; exact mm_at _ src i⟩
  have hd : ∀ i, i < (bytes v.mem dict klen).length → s.m (dict.toNat + i) = (bytes v.mem dict klen).getD i 0 :=
    fun i hi => by rw [bytes_length] at hi; rw [bytes_getD hi, hm]; exact mm_at _ dict i
  unfold Block.decode world before
  split <;> rename_i c
  · have r := Dec.decodeBlock_ok (arch := arch) (W := ⟨dict.toNat, dst.toNat, dst.toNat + dlen, src.toNat, src.toNat + slen, dict.toNat, dict.toNat, avx2, pfw⟩)
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, dhi, shi, by dsimp only; omega, by dsimp only; omega,
        fun a h1 h2 h3 => apart apS (by omega) (by omega) h1 h2 h3.1 h3.2, fun a h1 h2 h3 => by dsimp only at h1 h2; omega, .inr ⟨rfl, rfl⟩⟩
      (src := bytes v.mem src slen) (dict := []) (pre := bytes v.mem dict klen) s ⟨hs.lo, hs.len, hs.at_⟩ rfl (fun i hi => by simp at hi)
      (by rw [bytes_length]; exact c) hd
    have e := sequences_out (d := bytes v.mem dict klen) dlen (bytes v.mem src slen).length (bytes v.mem src slen) []
    rw [bytes_length, List.append_nil] at e
    rw [hm] at r
    dsimp only at r
    rw [show dst.toNat + dlen - dict.toNat = klen + dlen by omega, e] at r
    split at r <;> rename_i h
    · rw [ite_eq_left h]; exact r
    · rw [ite_eq_right h]; exact r
  · have r := Dec.decodeBlock_ok (arch := arch) (W := ⟨dst.toNat, dst.toNat, dst.toNat + dlen, src.toNat, src.toNat + slen, dict.toNat, dict.toNat + klen, avx2, pfw⟩)
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, dhi, shi, khi, by dsimp only; omega,
        fun a h1 h2 h3 => apart apS (by omega) (by omega) h1 h2 h3.1 h3.2, fun a h1 h2 h3 => apart apK (by omega) (by omega) h1 h2 h3.1 h3.2,
        .inl ⟨rfl, fun h => absurd h c⟩⟩
      (src := bytes v.mem src slen) (dict := bytes v.mem dict klen) (pre := []) s ⟨hs.lo, hs.len, hs.at_⟩ (by rw [bytes_length]) hd rfl (fun i hi => by simp at hi)
    rw [hm] at r
    dsimp only at r
    rw [Nat.add_sub_cancel_left] at r
    simpa only [List.nil_append, Option.map_id'] using r

/-! ### After -/
theorem call_done (l : Stack g v) (p : FPre S v dst src dict dlen slen klen) {u : St}
    (q : Dec.Post (world dst src dict dlen slen klen avx2 pfw) (mm v.mem)
      ((Block.decode (bytes v.mem dict klen) dlen (bytes v.mem src slen)).map (before v.mem dst dict klen ++ ·)) u)
    (mr : Mr (lay g S) (world dst src dict dlen slen klen avx2 pfw).env (v.sp.toNat + g) (mm t.mem) u)
    (sp : t.sp = v.sp) (tup : t.up = v.up) (kept : t.kept = v.kept) : FDone S v t dst src dict dlen slen klen := by
  obtain ⟨g8, up, gap, fr⟩ := l
  have ⟨_, wr, _, _, _, _, _, _, dhi, shi, khi, sphi, splo, low, _, _, stD, stS, stK⟩ := p
  simp only [Call.Apart, up, gap] at stD stS stK sphi splo
  have ⟨w1, w2, _, _, w5⟩ := world_eq (dst := dst) (src := src) (dict := dict) (dlen := dlen) (slen := slen) (klen := klen) (avx2 := avx2) (pfw := pfw) v.mem
  obtain ⟨q1, q2⟩ := q
  rw [w1, w2] at q1 q2
  have rt : (t.word 72).toNat = u.o0 := by
    rw [word_at (by rw [sp, tup, up]; omega), sp, tup, up]
    refine Eq.trans ?_ (mr.out .o0 (by change _ ≤ 8; decide)); congr 1; simp only [lay, Out.pos]; omega
  have tm : ∀ x : Addr, ¬ Hid (lay g S) (world dst src dict dlen slen klen avx2 pfw).env (v.sp.toNat + g) x.toNat → t.mem x = u.m x.toNat := fun x hx => by
    rw [← mr.o _ x.isLt hx, mm_self]
  refine ⟨?_, fun x h h' => ?_, sp, kept⟩
  · generalize Block.decode _ _ _ = o at q2 ⊢
    cases o with
    | none => exact BitVec.eq_of_toNat_eq (rt.trans q2)
    | some out =>
      obtain ⟨q2, q3, q4⟩ := q2
      simp only [List.length_append] at q2 q3 q4
      refine ⟨BitVec.eq_of_toNat_eq ?_, by omega, ?_⟩
      · rw [rt, BitVec.toNat_ofNat]; omega
      · apply List.ext_getElem bytes_length
        intro i h1 h2
        have := q4 ((before v.mem dst dict klen).length + i) (by omega)
        rw [← Nat.add_assoc, w5, Dec.getD_app, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this
        have e : (dst + BitVec.ofNat 64 i).toNat = dst.toNat + i := by bv_omega
        simp only [bytes, List.getElem_map, List.getElem_range]
        rw [tm _ (by rw [hid_iff]; omega), e]
        simpa [List.getD_eq_getElem?_getD, h2] using this
  · have f72 := fp_at (v := v) (off := 72) (by omega)
    have N {r : Region} (hr : r ∈ v.wr) (h1 : r.base.toNat ≤ x.toNat) (h2 : x.toNat < r.base.toNat + r.len) : False :=
      h r hr (by simp only [Region.Contains]; bv_omega)
    simp only [Call.Below, gap] at h'
    rw [tm x ?_, q1 _ ?_, mm_self]
    · intro ⟨h1, h2⟩; exact N (r := ⟨dst, dlen⟩) (by rw [wr]; simp) h1 h2
    · rw [hid_iff]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h1)
      · refine N (r := ⟨BitVec.ofNat 64 (v.sp.toNat + g), 104⟩) (by rw [wr, fr]; simp) ?_ ?_ <;> simp only [BitVec.toNat_ofNat] <;> omega
      · exact N (r := ⟨v.fp 72, 8⟩) (by rw [wr]; simp) (by rw [f72]; omega) (by rw [f72]; simp only; omega)
      · omega

/-! ### `FPre` can be met: 6 bytes of `src`, "abc" and then 5 bytes from 2 back, 8 bytes of `dst`, and no `dict` or one right before `dst` -/
/-- FP is `p` above 65536. `dict` has `k` bytes at `d`. -/
def exMem (p d k : Nat) : Mem := fun a => match a.toNat with
  | 40961 => 97 | 40962 => 98 | 40963 => 99 | 40964 => 2 | 40960 => 0x31
  | n => match n - p with
    | 65537 => 0x80 | 65544 => 8     -- dst = 32768, len 8
    | 65561 => 0xa0 | 65568 => 6     -- src = 40960, len 6
    | 65584 => BitVec.ofNat 8 d | 65585 => BitVec.ofNat 8 (d / 256) | 65592 => BitVec.ofNat 8 k
    | _ => 0
/-- There the decoder returns 8, having written "abcbcbcb". -/
theorem ex_done (hs : bytes v.mem 40960 6 = [0x31, 97, 98, 99, 2, 0]) (h : FDone S v t 32768 40960 49152 8 6 0) :
    t.word 72 = 8 ∧ bytes t.mem 32768 8 = [97, 98, 99, 98, 99, 98, 99, 98] := by
  have r := h.result
  rw [hs, show bytes v.mem 49152 0 = [] from rfl,
    show Block.decode [] 8 [0x31, 97, 98, 99, 2, 0] = some [97, 98, 99, 98, 99, 98, 99, 98] by decide] at r
  exact ⟨r.1, r.2.2⟩
end Lz4.Decode
