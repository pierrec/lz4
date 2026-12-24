import Lz4.Memory
import Lz4.Fast.All
/-! From what `Contract.lean` says a call is given to what the proof on the machine needs, and from what that proof gives to what
`Contract.lean` promises. The same for both architectures but for the frame. -/
namespace Lz4.Fast
open VG (Mem Addr Region)
open Lz4.Enc (Inv)

variable {v t : Call} {dst src tab use : Addr} {dlen slen si stop di anchor : Nat}

def world (dst src tab use : Addr) (dlen slen si stop di anchor : Nat) : World :=
  ⟨dst.toNat, dst.toNat + dlen, src.toNat, src.toNat + slen, tab.toNat, use.toNat, si, stop, di, anchor, useLen use / 4⟩
theorem useLen_cases (use : Addr) : (use = 0 ∧ useLen use = 0) ∨ (use ≠ 0 ∧ useLen use = 8192) := by
  unfold useLen; split <;> simp_all

/-- Where the function has its arguments and results. `p` and `slots` are the architecture's. -/
def lay (p : Nat) (slots : List N) : Layout Arg := ⟨p, slots, Arg.off, 96, 24, 0, 0⟩
variable {p : Nat} {slots : List N}

/-! ### Before -/
theorem call_fx (l : Lay (lay p slots) v) (e : EPre v dst src tab use dlen slen si stop di anchor) :
    Fx (lay p slots) (world dst src tab use dlen slen si stop di anchor).env v.sp.toNat v.rd v.wr := by
  obtain ⟨up, fr, l⟩ := l
  have pq := l.pq
  obtain ⟨⟨rd, wr, _, _, _, _, _, _, dhi, shi, thi, uhi, sphi, _, dt, du, st, su, tu, kd, ks, kt, ku⟩, _, _, _, _, _, _, _⟩ := e
  generalize hq : (lay p slots).q = q at *
  dsimp only [lay] at up pq
  have f0 := fp_eq (v := v) (off := 0) (by omega); have f96 := fp_eq (v := v) (off := 96) (by omega)
  rw [Nat.add_zero, up] at f0; rw [up] at f96
  -- Where the bitmap is, if there is one.
  have U := useLen_cases use
  have um : useLen use = 4 * (useLen use / 4) := by omega
  have H {b : Addr} {n : Nat} (hb : b.toNat + n < 2 ^ 48) (k : Region.Disjoint ⟨v.sp, v.up + 120⟩ ⟨b, n⟩) (s : Region.Disjoint ⟨tab, 131072⟩ ⟨b, n⟩)
      (u : Region.Disjoint ⟨use, useLen use⟩ ⟨b, n⟩) {a : Nat} (h1 : b.toNat ≤ a) (h2 : a < b.toNat + n) :
      ¬ Hid (lay p slots) (world dst src tab use dlen slen si stop di anchor).env v.sp.toNat a := by
    unfold Hid; rw [hq]; dsimp only [lay, World.env, world, size]
    rintro (⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩)
    · exact apart k (by omega) (by omega) (by omega) (by omega) h1 h2
    · exact apart k (by omega) (by omega) (by omega) (by omega) h1 h2
    · exact apart s (by omega) (by omega) q1 (by omega) h1 h2
    · exact apart u (by omega) (by omega) q1 (by omega) h1 h2
    · omega
    · omega
  have self (x : Addr) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have at' := apart' kt (by omega) (by omega) (by omega) (by omega)
  have z : use = 0 → use.toNat = 0 := fun h => by rw [h]; rfl
  have au : Dj v.sp.toNat (v.up + 120) use.toNat (useLen use) := by
    rcases U with ⟨h, _⟩ | _
    · have := z h; omega
    · exact apart' ku (by omega) (by omega) (by omega) (by omega)
  have tu : Dj tab.toNat 131072 use.toNat (useLen use) := by
    rcases U with ⟨h, _⟩ | _
    · have := z h; omega
    · exact apart' tu (by omega) (by omega) (by omega) (by omega)
  refine ⟨l, fun k => by cases k <;> simp [World.env, size], ?_, ?_, by simp [World.env], ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0), ?_, ?_, fun h => absurd h (Nat.lt_irrefl 0),
    fun h => absurd h (Nat.lt_irrefl 0)⟩ <;> (try rw [hq])
  all_goals try dsimp only [lay, World.env, world, size]
  · omega
  · intro k; cases k <;> dsimp only <;> omega
  · intro n w (⟨h1, h2⟩ : src.toNat ≤ n ∧ n + w ≤ src.toNat + slen)
    exact ⟨by omega, fun A e => in_appl (in_reg (b := src.toNat) (l := slen) (by rw [rd, self]; simp) e h1 h2 (by omega)), fun j hj => H shi ks st su (by omega) (by omega)⟩
  · intro n w (⟨h1, h2⟩ : dst.toNat ≤ n ∧ n + w ≤ dst.toNat + dlen)
    refine ⟨by omega, fun A e => in_reg (b := dst.toNat) (l := dlen) (by rw [wr, self]; simp) e h1 h2 (by omega), fun j hj => ⟨H dhi kd dt du (by omega) (by omega), fun h => ?_⟩⟩
    exact apart kd (by omega) (by omega) (x := n + j) (by omega) (by omega) (by omega) (by omega)
  · rw [rd, f0]; simp
  · rw [wr, f96]; simp
  · intro h; rw [wr, self]; simp [fr h]
  · intro k; cases k <;> dsimp only <;> rw [wr, self]
    · simp
    · rw [← um]; simp
  · change Dj tab.toNat (2 * 65536) use.toNat (4 * _); rw [← um]; omega
  · intro k; cases k <;> dsimp only <;> omega

/-- The arguments. -/
theorem call_args (l : Lay (lay p slots) v) (e : EPre v dst src tab use dlen slen si stop di anchor) (a : Arg) :
    le (mm v.mem) (v.sp.toNat + (lay p slots).p + (lay p slots).off a) 8 = (world dst src tab use dlen slen si stop di anchor).env.arg a := by
  rw [← l.up]; dsimp only [lay, World.env]
  have := a.off_le; have := e.sphi; have := e.dhi; have := e.shi; have := e.stop'; have := e.lt
  have il := e.inv.seqs.le; rw [bytes_length] at il
  have fits := e.inv.fits; have ia := e.inv.anchor
  simp only [stOf, bytes_length] at fits ia il
  rw [← word_at (by omega)]
  cases a <;> simp only [Arg.off, World.arg, world]
  · rw [e.a0]
  · rw [e.a8, BitVec.toNat_ofNat]; omega
  · rw [e.a24]
  · rw [e.a32, BitVec.toNat_ofNat]; omega
  · rw [e.a48]
  · rw [e.a56]
  · rw [e.a64, BitVec.toNat_ofNat]; omega
  · rw [e.a72, BitVec.toNat_ofNat]; omega
  · rw [e.a80, BitVec.toNat_ofNat]; omega
  · rw [e.a88, BitVec.toNat_ofNat]; omega

theorem call_pre (e : EPre v dst src tab use dlen slen si stop di anchor) {s : St} (hm : s.m = mm v.mem) (ht : s.t = fun h => le (mm v.mem) (tab.toNat + 2 * h) 2)
    (hu : s.u = fun h => le (mm v.mem) (use.toNat + 4 * h) 4) :
    Pre (world dst src tab use dlen slen si stop di anchor) (bytes v.mem src slen) (bytes v.mem dst di) (mm v.mem) s := by
  have ⟨⟨_, _, _, _, _, _, _, _, dhi, shi, thi, uhi, _, ds, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, inv, lt, stop'⟩ := e
  have fits := inv.fits; have ia := inv.anchor
  simp only [stOf, bytes_length] at fits ia
  refine ⟨⟨by simp [world, bytes_length], fun i hi => ?_, by simp [world], by rw [bytes_length]; exact stop', shi, dhi, fun h => ?_, fun a h1 h2 h3 => ?_⟩, inv.seqs,
    by simp [world, bytes_length], by simp only [world, bytes_length]; omega, fun i hi => ?_, ia, lt, hm, ?_⟩
  · rw [bytes_length] at hi; rw [bytes_getD hi]; exact mm_at _ src i
  · rcases useLen_cases use with ⟨z, _⟩ | ⟨_, n⟩
    · exact absurd (by rw [z]; rfl) h
    · simp only [world]; omega
  · exact apart ds (by omega) (by omega) h1 h2 h3.1 h3.2
  · rw [bytes_length] at hi; rw [bytes_getD hi]; exact mm_at _ dst i
  · rw [ht, hu]; intro i hi h
    have := inv.table i hi (by
      simp only [stOf, Bool.or_eq_true, decide_eq_true_eq]
      by_cases z : use = 0
      · exact .inl z
      · have := useLen_cases use
        rw [rw32 (n := use.toNat + 4 * (i / 32)) (by bv_omega)]
        exact .inr (h.resolve_left fun e => z (BitVec.eq_of_toNat_eq e)))
    simp only [stOf] at this; rw [rw16 (n := tab.toNat + 2 * i) (by bv_omega)] at this; exact this

/-! ### After -/
theorem call_done (l : Lay (lay p slots) v) (e : EPre v dst src tab use dlen slen si stop di anchor) {u : St}
    (h : Post (world dst src tab use dlen slen si stop di anchor) (bytes v.mem src slen) (mm v.mem) u)
    (mr : Mr (lay p slots) (world dst src tab use dlen slen si stop di anchor).env v.sp.toNat (mm t.mem) u) (sp : t.sp = v.sp) (tup : t.up = v.up) (kept : t.kept = v.kept) :
    EDone v t dst src tab use dlen slen stop := by
  have X := call_fx l e
  obtain ⟨up, fr, _⟩ := l
  generalize hq : (lay p slots).q = q at fr
  dsimp only [lay] at up
  have ⟨⟨_, wr, _, _, _, _, _, _, dhi, shi, thi, uhi, sphi, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩ := e
  obtain ⟨q1, q2⟩ := h
  have wd {off n} (h : off ≤ 112) (r : le (mm t.mem) (v.sp.toNat + p + off) 8 = n) : (t.word off).toNat = n := by
    rw [word_at (by rw [sp, tup]; omega), sp, tup, up]; exact r
  have r1 : _ = u.o0 := wd (off := 96) (by omega) (mr.out .o0 (by change _ ≤ 24; decide))
  have r2 : _ = u.o1 := wd (off := 104) (by omega) (mr.out .o1 (by change _ ≤ 24; decide))
  have r3 : _ = u.o2 := wd (off := 112) (by omega) (mr.out .o2 (by change _ ≤ 24; decide))
  have tm : ∀ x : Addr, ¬ Hid (lay p slots) (world dst src tab use dlen slen si stop di anchor).env v.sp.toNat x.toNat → t.mem x = u.m x.toNat := fun x hx => by
    rw [← mr.o _ x.isLt hx, mm_self]
  refine ⟨?_, ⟨fun x h _ => ?_, sp, kept⟩⟩
  · rcases q2 with ⟨q2, q3⟩ | ⟨enc, q2, q3, q4, q5, q6, q9, q7, q8⟩
    · have : t.word 104 = -1 := BitVec.eq_of_toNat_eq (r2.trans q2)
      simp only [resOf, this, ite_true]
      rw [bytes_length] at q3; simpa [world] using q3
    · simp only [world] at q4 q7
      have ne : ¬ t.word 104 = -1 := fun e => by
        rw [e, q3] at r2; change 18446744073709551615 = _ at r2; omega
      simp only [resOf, ne, ite_false]
      have eo : bytes t.mem dst enc.length = enc := by
        apply List.ext_getElem bytes_length
        intro i h1 h2
        have := q7 i h2
        have e : (dst + BitVec.ofNat 64 i).toNat = dst.toNat + i := by bv_omega
        simp only [bytes, List.getElem_map, List.getElem_range]
        rw [tm _ (by rw [e]; exact ((X.store (dst.toNat + i) 1 (by dsimp only [World.env, InD, world]; omega)).2.2 0 (by decide)).1), e]
        simpa [List.getD_eq_getElem?_getD, h2] using this
      rw [r1, r2, r3, q3]
      refine ⟨⟨by simp only [stOf, eo]; exact q2, by simp only [stOf, eo]; omega, q5, fun i hi hu => ?_⟩, q6, by rw [bytes_length] at q9; exact q9⟩
      simp only [stOf] at hu ⊢
      rw [rw16 (n := tab.toNat + 2 * i) (by bv_omega)]
      have a := mr.tab .t i hi
      dsimp only [World.env, world, size, St.tab] at a; rw [a]
      rcases useLen_cases use with ⟨z, _⟩ | ⟨z, n⟩
      · exact q8 i hi (.inl (by simp only [world]; rw [z]; rfl))
      · rw [decide_eq_false z, Bool.false_or, rw32 (n := use.toNat + 4 * (i / 32)) (by bv_omega)] at hu
        have b := mr.tab .u (i / 32) (by simp only [world]; omega)
        dsimp only [World.env, world, size, St.tab] at b; rw [b] at hu
        exact q8 i hi (.inr hu)
  · have f96 := fp_at (v := v) (off := 96) (by omega)
    have N {r : Region} (hr : r ∈ v.wr) (h1 : r.base.toNat ≤ x.toNat) (h2 : x.toNat < r.base.toNat + r.len) : False :=
      h r hr (by simp only [Region.Contains]; bv_omega)
    have w := wr
    rw [tm x ?_, q1 _ ?_, mm_self]
    · intro ⟨h1, h2⟩; exact N (r := ⟨dst, dlen⟩) (by rw [w]; simp) h1 h2
    · unfold Hid; rw [hq]; dsimp only [lay, World.env, world, size]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact N (r := ⟨v.sp, q⟩) (by rw [w]; simp [fr (by omega)]) h1 h2
      · exact N (r := ⟨v.fp 96, 24⟩) (by rw [w]; simp) (by rw [f96, up]; exact h1) (by rw [f96, up]; exact h2)
      · exact N (r := ⟨tab, 131072⟩) (by rw [w]; simp) h1 (by dsimp only; omega)
      · have := useLen_cases use
        exact N (r := ⟨use, useLen use⟩) (by rw [w]; simp) h1 (by dsimp only; omega)
      · omega
      · omega

/-! ### `EPre` can be met: 15 zeros to compress into 32 bytes, with an empty table -/
def exMem (p : Nat) (u : VG.Byte) : Mem := fun a => match a.toNat - p with
  | 65537 => 0x80 | 65544 => 32               -- dst = 32768, len 32
  | 65561 => 0xa0 | 65568 => 15               -- src = 40960, len 15
  | 65586 => 0x10 | 65594 => u                -- table = 1048576, inUse = 2097152 if `u` is 0x20, nil if it is 0
  | 65608 => 1                                -- stop = 1; si, di and anchor are 0
  | _ => 0
theorem ex_zero {p n : Nat} {u} (hp : p ≤ 1000) (h : 1048576 ≤ n) (h' : n < 2105344) : exMem p u (BitVec.ofNat 64 n) = 0 := by
  have : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  unfold exMem; rw [this]; split <;> first | omega | rfl
theorem ex_inv {p : Nat} (hp : p ≤ 1000) (hs : bytes (exMem p 0x20) 40960 15 = List.replicate 15 0) :
    Inv (bytes (exMem p 0x20) 40960 15) 32 (stOf (exMem p 0x20) 32768 1048576 2097152 0 0 0) := by
  refine ⟨.nil, Nat.zero_le _, Nat.le_refl _, fun h hh u => ?_⟩
  have e : ((2097152 : Addr) + BitVec.ofNat 64 (4 * (h / 32))).toNat = 2097152 + 4 * (h / 32) := by bv_omega
  have z : ((exMem p 0x20).read (2097152 + BitVec.ofNat 64 (4 * (h / 32))) 4).toNat = 0 := by
    rw [mread e 4]; simp only [le, mm]
    rw [ex_zero hp (by omega) (by omega), ex_zero hp (by omega) (by omega), ex_zero hp (by omega) (by omega), ex_zero hp (by omega) (by omega)]; rfl
  simp only [stOf, Mem.readW, BitVec.toNat_setWidth, show ((2097152 : Addr) = 0) = False by decide, decide_false, Bool.false_or] at u
  rw [z] at u; simp at u
theorem ex_inv_nil {p : Nat} (hp : p ≤ 1000) : Inv (bytes (exMem p 0) 40960 15) 32 (stOf (exMem p 0) 32768 1048576 0 0 0 0) := by
  refine ⟨.nil, Nat.zero_le _, Nat.le_refl _, fun h hh _ => ?_⟩
  have e : ((1048576 : Addr) + BitVec.ofNat 64 (2 * h)).toNat = 1048576 + 2 * h := by bv_omega
  simp only [stOf]; rw [rw16 e]; simp only [le, mm]
  rw [ex_zero hp (by omega) (by omega), ex_zero hp (by omega) (by omega)]; decide
/-- There the compressor returns with `Inv` still true and `si` at 1 or more: 32 bytes are more than `CompressBlockBound`. -/
theorem ex_done (hs : bytes v.mem 40960 15 = List.replicate 15 0) (h : EDone v t 32768 40960 1048576 2097152 32 15 1) :
    ∃ s', resOf t 32768 1048576 2097152 = some s' ∧ Inv (List.replicate 15 0) 32 s' ∧ 1 ≤ s'.si := by
  have r := h.result
  rw [hs] at r
  cases e : resOf t 32768 1048576 2097152 with
  | none => rw [e] at r; exact absurd r (by decide)
  | some s' => rw [e] at r; exact ⟨s', rfl, r.1, r.2.1⟩
end Lz4.Fast
