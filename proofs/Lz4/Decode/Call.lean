import Lz4.Memory
import Lz4.Decode.DecAll
/-! From what `Contract.lean` says that `decodeBlock` is given to what the proof on the machine needs, and from what that proof gives
to what `Contract.lean` promises. The same for both architectures but for `g`. -/
namespace Lz4.Decode
open VG (Mem Addr Region)

/-- FP is 120 above SP on amd64. On arm64, where `g` is 8, the frame starts at SP+8 and FP is 136 above SP. -/
structure Stack (g : Nat) (v : Call) : Prop where
  g8 : g ≤ 8
  up : v.up = 120 + 2 * g
  gap : v.gap = g
  fr : v.frame = [⟨BitVec.ofNat 64 (v.sp.toNat + g), 104⟩]
/-- Where the function has its frame, arguments and result, above SP + `g`. -/
def lay (g S : Nat) : Layout Arg := ⟨120 + g, slots, Arg.off, 72, 8, g, S⟩
variable {v t : Call} {dst src dict : Addr} {g S dlen slen klen : Nat} {avx2 pfw : Bool} {arch : Arch}

def world (dst src dict : Addr) (dlen slen klen : Nat) (avx2 pfw : Bool) : World :=
  ⟨dst.toNat, dst.toNat + dlen, src.toNat, src.toNat + slen, dict.toNat, dict.toNat + klen, avx2, pfw⟩

theorem lay_calls : (lay g S).Calls :=
  ⟨rfl, rfl, rfl, fun n hn => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, by show 24 ≤ 8 * List.idxOf _ slots; decide⟩⟩
theorem hid_iff {W : World} {F a : Nat} : Hid (lay g S) W.env F a ↔
    (F ≤ a ∧ a < F + 104) ∨ (F + (192 + g) ≤ a ∧ a < F + (200 + g)) ∨ (F - 2 * g - S ≤ a ∧ a < F - 2 * g) := by
  unfold Hid; rw [show (lay g S).q = 104 from rfl]; dsimp only [lay, World.env]; omega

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
  · dsimp only [World.env, Rd, InD, world] at o
    refine ⟨by omega, fun A e => ?_, fun j hj => by rw [hid_iff]; omega⟩
    rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩ | ⟨o1, o2⟩
    · exact in_app (in_reg (b := dst.toNat) (l := dlen) (by rw [wr, self]; simp) e o1 o2 (by omega))
    · exact in_appl (in_reg (b := src.toNat) (l := slen) (by rw [rd, self]; simp) e o1 o2 (by omega))
    · exact in_appl (in_reg (b := dict.toNat) (l := klen) (by rw [rd, self]; simp) e o1 o2 (by omega))
  · obtain ⟨o1, o2⟩ : dst.toNat ≤ n ∧ n + w ≤ dst.toNat + dlen := o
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
  cases a <;> simp only [Arg.off, World.arg, world]
  · rw [p.a0]
  · rw [p.a8, BitVec.toNat_ofNat]; omega
  · rw [p.a24]
  · rw [p.a32, BitVec.toNat_ofNat]; omega
  · rw [p.a48]
  · rw [p.a56, BitVec.toNat_ofNat]; omega

/-- What the machine does for the call. -/
theorem call_ok (p : FPre S v dst src dict dlen slen klen) {s : St} (hm : s.m = mm v.mem) :
    At arch (world dst src dict dlen slen klen avx2 pfw)
      (Dec.Post (world dst src dict dlen slen klen avx2 pfw) (mm v.mem) (Block.decode (bytes v.mem dict klen) dlen (bytes v.mem src slen))) .L_entry s := by
  have ⟨_, _, _, _, _, _, _, _, dhi, shi, khi, _, _, low, apS, apK, _, _, _⟩ := p
  have r := Dec.decodeBlock_ok (arch := arch) (W := world dst src dict dlen slen klen avx2 pfw)
    ⟨by simp [world], by simp [world], by simp [world], dhi, shi, khi, by simp only [world]; omega,
      fun a h1 h2 h3 => apart apS (by omega) (by omega) h1 h2 h3.1 h3.2, fun a h1 h2 h3 => apart apK (by omega) (by omega) h1 h2 h3.1 h3.2⟩
    (src := bytes v.mem src slen) (dict := bytes v.mem dict klen) s
    ⟨Nat.le_refl _, by rw [bytes_length]; rfl, fun i hi => by rw [bytes_length] at hi; rw [bytes_getD hi, hm]; exact mm_at _ src i⟩
    (by rw [bytes_length]; rfl) (fun i hi => by rw [bytes_length] at hi; rw [bytes_getD hi, hm]; exact mm_at _ dict i)
  rwa [hm, show (world dst src dict dlen slen klen avx2 pfw).hi - (world dst src dict dlen slen klen avx2 pfw).lo = dlen by simp [world]] at r

/-! ### After -/
theorem call_done (l : Stack g v) (p : FPre S v dst src dict dlen slen klen) {u : St}
    (q : Dec.Post (world dst src dict dlen slen klen avx2 pfw) (mm v.mem) (Block.decode (bytes v.mem dict klen) dlen (bytes v.mem src slen)) u)
    (mr : Mr (lay g S) (world dst src dict dlen slen klen avx2 pfw).env (v.sp.toNat + g) (mm t.mem) u)
    (sp : t.sp = v.sp) (tup : t.up = v.up) (kept : t.kept = v.kept) : FDone S v t dst src dict dlen slen klen := by
  obtain ⟨g8, up, gap, fr⟩ := l
  have ⟨_, wr, _, _, _, _, _, _, dhi, shi, khi, sphi, splo, low, _, _, stD, stS, stK⟩ := p
  simp only [Call.Apart, up, gap] at stD stS stK sphi splo
  obtain ⟨q1, q2⟩ := q
  have rt : (t.word 72).toNat = u.o0 := by
    rw [word_at (by rw [sp, tup, up]; omega), sp, tup, up]
    refine Eq.trans ?_ (mr.out .o0 (by change _ ≤ 8; decide)); congr 1; simp only [lay, Out.pos]; omega
  have tm : ∀ x : Addr, ¬ Hid (lay g S) (world dst src dict dlen slen klen avx2 pfw).env (v.sp.toNat + g) x.toNat → t.mem x = u.m x.toNat := fun x hx => by
    rw [← mr.o _ x.isLt hx, mm_self]
  refine ⟨?_, fun x h h' => ?_, sp, kept⟩
  · rw [show (world dst src dict dlen slen klen avx2 pfw).hi - (world dst src dict dlen slen klen avx2 pfw).lo = dlen by simp [world]] at q2
    generalize Block.decode _ _ _ = o at q2 ⊢
    cases o with
    | none => exact BitVec.eq_of_toNat_eq (rt.trans q2)
    | some out =>
      obtain ⟨q2, q3, q4⟩ := q2
      refine ⟨BitVec.eq_of_toNat_eq ?_, q3, ?_⟩
      · rw [rt, q2, BitVec.toNat_ofNat]; omega
      · apply List.ext_getElem bytes_length
        intro i h1 h2
        have := q4 i h2
        have e : (dst + BitVec.ofNat 64 i).toNat = dst.toNat + i := by bv_omega
        simp only [bytes, List.getElem_map, List.getElem_range]
        rw [tm _ (by rw [hid_iff]; omega), e]
        simpa [world, List.getD_eq_getElem?_getD, h2] using this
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

/-! ### `FPre` can be met: 6 bytes of `src`, "abc" and then 5 bytes from 2 back, no `dict`, and 8 bytes of `dst` -/
/-- FP is `p` above 65536. -/
def exMem (p : Nat) : Mem := fun a => match a.toNat with
  | 40961 => 97 | 40962 => 98 | 40963 => 99 | 40964 => 2 | 40960 => 0x31
  | n => match n - p with
    | 65537 => 0x80 | 65544 => 8     -- dst = 32768, len 8
    | 65561 => 0xa0 | 65568 => 6     -- src = 40960, len 6
    | 65585 => 0xc0                  -- dict = 49152, len 0
    | _ => 0
/-- There the decoder returns 8, having written "abcbcbcb". -/
theorem ex_done (hs : bytes v.mem 40960 6 = [0x31, 97, 98, 99, 2, 0]) (h : FDone S v t 32768 40960 49152 8 6 0) :
    t.word 72 = 8 ∧ bytes t.mem 32768 8 = [97, 98, 99, 98, 99, 98, 99, 98] := by
  have r := h.result
  rw [hs, show bytes v.mem 49152 0 = [] from rfl,
    show Block.decode [] 8 [0x31, 97, 98, 99, 2, 0] = some [97, 98, 99, 98, 99, 98, 99, 98] by decide] at r
  exact ⟨r.1, r.2.2⟩
end Lz4.Decode
