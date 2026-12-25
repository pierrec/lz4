import Lz4.Memory
import Lz4.HC.Search
/-! From what `Contract.lean` says a call is given to what the proof on the machine needs, and from what that proof gives to what
`Contract.lean` promises. As in `Fast/Call.lean`. -/
namespace Lz4.HC
open VG (Mem Addr Region)
open Lz4.Hc (Match Matches Tabs Found)

variable {w : Nat} {v t : Call} {src hash chain seqs : Addr} {slen start si low sn longest depth room : Nat} {was : Prop}

def world (was : Prop) (w : Nat) (src hash chain seqs : Addr) (slen start si low sn longest depth room : Nat) : World :=
  ⟨w, src.toNat, src.toNat + slen, hash.toNat, chain.toNat, seqs.toNat, start, si, low, sn, longest, depth, room, si, low, longest, 0, fun _ => 0, was⟩

/-- Where the functions have their arguments and results. `p` and `slots` are the architecture's. -/
def lay (p : Nat) (slots : List N) : Layout Arg := ⟨p, slots, Arg.off, 88, 16, 0, 0⟩
variable {p : Nat} {slots : List N}

theorem call_fx (hw : w = 2 ∨ w = 4) (l : Lay (lay p slots) v) (e : HPre w v src hash chain seqs slen start si low sn longest depth room) :
    Fx (lay p slots) (world was w src hash chain seqs slen start si low sn longest depth room).env v.sp.toNat v.rd v.wr := by
  obtain ⟨up, fr, l⟩ := l
  have pq := l.pq
  have ⟨rd, wr⟩ : v.rd = _ ∧ v.wr = _ := ⟨e.rd, e.wr⟩
  have shi := e.shi; have hhi := e.hhi; have chi := e.chi; have qhi := e.qhi; have sphi := e.sphi; have hs := e.hs; have cs := e.cs; have qs := e.qs
  have hc := e.hc; have hq := e.hq; have cq := e.cq; have ks := e.ks; have kh := e.kh; have kc := e.kc; have kq := e.kq; have r1 := e.r1
  have w1 : 0 < w * 65536 := by omega
  generalize hq' : (lay p slots).q = q at *
  dsimp only [lay] at up pq
  have f0 := fp_eq (v := v) (off := 0) (by omega); have f88 := fp_eq (v := v) (off := 88) (by omega)
  rw [Nat.add_zero, up] at f0; rw [up] at f88
  have self (x : Addr) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc := apart' hc (by omega) (by omega) (by omega) (by omega); have hq := apart' hq (by omega) (by omega) (by omega) (by omega)
  have cq := apart' cq (by omega) (by omega) (by omega) (by omega); have kh := apart' kh (by omega) (by omega) (by omega) (by omega)
  have kc := apart' kc (by omega) (by omega) (by omega) (by omega); have kq := apart' kq (by omega) (by omega) (by omega) (by omega)
  refine ⟨l, fun _ => hw, ?_, ?_, ?_, ?_, fun _ _ h => h.elim, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;> (try rw [hq'])
  all_goals try dsimp only [lay, World.env, world]
  · omega
  · intro k; cases k <;> assumption
  · exact qhi
  · intro n z (⟨h1, h2⟩ : src.toNat ≤ n ∧ n + z ≤ src.toNat + slen)
    refine ⟨by omega, fun A e => in_appl (in_reg (b := src.toNat) (l := slen) (by rw [rd, self]; simp) e h1 h2 (by omega)), fun j hj => ?_⟩
    unfold Hid; rw [show Layout.q ⟨p, slots, Arg.off, 88, 16, 0, 0⟩ = q from hq']; dsimp only
    rintro (⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩)
    · exact apart ks (by omega) (by omega) (by omega) (by omega) (x := n + j) (by omega) (by omega)
    · exact apart ks (by omega) (by omega) (by omega) (by omega) (x := n + j) (by omega) (by omega)
    · exact apart hs (by omega) (by omega) q1 q2 (by omega) (by omega)
    · exact apart cs (by omega) (by omega) q1 q2 (by omega) (by omega)
    · exact apart qs (by omega) (by omega) q1 q2 (by omega) (by omega)
    · omega
  · rw [rd, f0]; simp
  · rw [wr, f88]; simp
  · intro h; rw [wr, self]; simp [fr h]
  · intro k; cases k <;> dsimp only <;> rw [wr, self] <;> simp
  · rw [wr, self]; simp
  · exact hc
  · intro k; cases k <;> dsimp only <;> omega
  · intro k; cases k <;> dsimp only <;> assumption
  · omega

/-- A run that may not store leaves memory as it was. -/
theorem next_m {A : Type} {E : Env A} (h : ∀ n w, ¬ E.wr n w) {s : St} {i : Op A} (o : ok E s i) : (next E s i).m = s.m := by
  have k := fun (s : St) d n => (set_keeps s d n).1
  cases i with
  | st | stx => exact (h _ _ o).elim
  | stx2 => exact (h _ _ o.1).elim
  | copy64 => exact (h _ _ o.2.1).elim
  | csel c d a b => dsimp only [next]; split <;> first | exact k _ _ _ | rfl
  | ldx d => cases d <;> rfl
  | ldx2 d e => cases d <;> cases e <;> rfl
  | tput t => cases t <;> rfl
  | res r => cases r <;> rfl
  | seen d z w q t => cases t <;> exact (k _ _ _).trans ((k _ _ _).trans (by first | exact k _ _ _ | rfl))
  | mark w q t => cases t <;> exact (k _ _ _).trans (by first | exact k _ _ _ | rfl)
  | cmp | cmpw | cmpm | test | tst | feat | splat | vzeroupper | prefetchw | qput => rfl
  | _ => exact k _ _ _
theorem keep {A Lab : Type} {E : Env A} (h : ∀ n w, ¬ E.wr n w) {code : Lab → List (Line (Op A) CC Lab)} {Q : St → Prop} {c s} (r : Runs (machine E) code Q c s) :
    Runs (machine E) code (fun t => Q t ∧ t.m = s.m) c s := by
  induction r with
  | ret q => exact .ret ⟨q, rfl⟩
  | i e _ ih =>
    refine .i e (ih.mono fun _ q => ⟨q.1, q.2.trans ?_⟩)
    simp only [machine] at e; split at e
    · next o => cases e; exact next_m h o
    · cases e
  | jmp _ ih => exact .jmp ih
  | taken o _ ih => exact .taken o ih
  | not o _ ih => exact .not o ih
  | call o => exact absurd o.2.1 (h _ _)

theorem max_le (hw : w = 2 ∨ w = 4) (e : HPre w v src hash chain seqs slen start si low sn longest depth room) : slen ≤ 2147483647 ∧ slen ≤ 256 ^ w := by
  have mx := e.max; rcases hw with rfl | rfl <;> simp at mx <;> omega

/-- The arguments. -/
theorem call_args (hw : w = 2 ∨ w = 4) (l : Lay (lay p slots) v) (e : HPre w v src hash chain seqs slen start si low sn longest depth room) (a : Arg) :
    le (mm v.mem) (v.sp.toNat + (lay p slots).p + (lay p slots).off a) 8 = (world was w src hash chain seqs slen start si low sn longest depth room).env.arg a := by
  rw [← l.up]; dsimp only [lay, World.env]
  have := a.off_le; have := e.sphi; have := max_le hw e; have := e.sn'; have := e.st; have := e.lo; have := e.si'; have := e.l5; have := e.d2; have := e.qhi
  rw [← word_at (by omega)]
  cases a <;> simp only [Arg.off, World.arg, world]
  · rw [e.a0]
  · rw [e.a8]
  · rw [e.a16]
  · rw [e.a24]
  · rw [e.a32, BitVec.toNat_ofNat]; omega
  · rw [e.a40, BitVec.toNat_ofNat]; omega
  · rw [e.a48, BitVec.toNat_ofNat]; omega
  · rw [e.a56, BitVec.toNat_ofNat]; omega
  · rw [e.a64, BitVec.toNat_ofNat]; omega
  · rw [e.a72, BitVec.toNat_ofNat]; omega
  · rw [e.a80, BitVec.toNat_ofNat]; omega

/-! ### The tables -/
theorem entry (hw : w = 2 ∨ w = 4) (m : Mem) {T : Addr} (hT : T.toNat + w * 65536 < 2 ^ 63) {i : Nat} (hi : i < 65536) :
    (m.read (T + BitVec.ofNat 64 (w * i)) w).toNat = le (mm m) (T.toNat + w * i) w := by
  have : w * i + w ≤ w * 65536 := by rcases hw with rfl | rfl <;> omega
  exact mread (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]) w
/-- `Tabs.Ok` sees only the first 65,536 entries. -/
theorem ok_congr {t t' : Tabs} {S a} (e1 : ∀ i, i < 65536 → t'.hash i = t.hash i) (e2 : ∀ i, i < 65536 → t'.chain i = t.chain i) (o : t.Ok S a) : t'.Ok S a :=
  ⟨o.lt, fun i hi => by rw [e1 i hi]; exact o.hash i hi, fun p hp hl => by rw [e2 _ (Nat.mod_lt _ (by decide))]; exact o.chain p hp hl⟩

theorem hashed_congr {src : List Lz4.Block.Byte} {t t' : Tabs} (e : ∀ i, i < 65536 → t'.hash i = t.hash i) (o : t.Hashed src) : t'.Hashed src := fun i hi => by
  rw [e i hi]; exact o i hi

theorem call_pre (hw : w = 2 ∨ w = 4) (e : HPre w v src hash chain seqs slen start si low sn longest depth room) {s : St}
    (ht : s.t = fun h => le (mm v.mem) (hash.toNat + w * h) w) (hu : s.u = fun h => le (mm v.mem) (chain.toNat + w * h) w) (hm : s.m = mm v.mem) :
    Pre (world ((tabsOf w v.mem hash chain).Hashed (bytes v.mem src slen)) w src hash chain seqs slen start si low sn longest depth room) (bytes v.mem src slen) s := by
  have mx := max_le hw e; have := e.sn'
  refine ⟨⟨by simp [world, bytes_length], e.shi, e.qhi, by rw [bytes_length]; exact e.sn', by rw [bytes_length]; omega,
    by rw [bytes_length]; exact mx.2, e.d1, e.d2, e.lo, e.si', e.l3, by rw [bytes_length]; exact e.l5, e.r1, e.r2⟩, rfl, rfl, rfl, rfl, e.st, ?_, fun i hi => ?_⟩
  · obtain ⟨S, o⟩ := e.tabs
    rw [ht, hu]
    exact ⟨S, ok_congr (t := tabsOf w v.mem hash chain) (fun i hi => (entry hw v.mem e.hhi hi).symm) (fun i hi => (entry hw v.mem e.chi hi).symm) o,
      hashed_congr (t := tabsOf w v.mem hash chain) fun i hi => (entry hw v.mem e.hhi hi).symm⟩
  · rw [bytes_length] at hi; rw [hm, bytes_getD hi]; exact mm_at _ src i

theorem call_done (hw : w = 2 ∨ w = 4) (l : Lay (lay p slots) v) (e : HPre w v src hash chain seqs slen start si low sn longest depth room) {u : St}
    (h : Post (world ((tabsOf w v.mem hash chain).Hashed (bytes v.mem src slen)) w src hash chain seqs slen start si low sn longest depth room) (bytes v.mem src slen) u)
    (mr : Mr (lay p slots) (world was w src hash chain seqs slen start si low sn longest depth room).env v.sp.toNat (mm t.mem) u) (hm : u.m = mm v.mem)
    (sp : t.sp = v.sp) (tup : t.up = v.up) (kept : t.kept = v.kept) : HDone w v t src hash chain seqs slen si low sn longest room := by
  obtain ⟨up, fr, _⟩ := l
  generalize hq : (lay p slots).q = q at fr
  dsimp only [lay] at up
  have sphi := e.sphi; have qhi := e.qhi; have hhi := e.hhi; have chi := e.chi
  obtain ⟨_, k, q1, h⟩ := h
  dsimp only [world] at q1 h
  rw [Nat.zero_add] at q1; rw [Nat.sub_zero] at h
  have kr : k ≤ room := by have := h.size; rwa [rd_length] at this
  have wd {off n} (h : off ≤ 96) (r : le (mm t.mem) (v.sp.toNat + p + off) 8 = n) : (t.word off).toNat = n := by
    rw [word_at (by rw [sp, tup]; omega), sp, tup, up]; exact r
  have r0 : _ = u.o0 := wd (off := 88) (by omega) (mr.out .o0 (by change _ ≤ 16; decide))
  have r1 : _ = u.o1 := wd (off := 96) (by omega) (mr.out .o1 (by change _ ≤ 16; decide))
  have sq : seqsOf t.mem seqs k = rd u.q 0 k := by
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have L : ∀ j, j < 3 * k → (t.mem.read (seqs + BitVec.ofNat 64 (4 * j)) 4).toNat = u.q j := fun j hj =>
      (mread (n := seqs.toNat + 4 * j) (by bv_omega) 4).trans (mr.q j (by change _ ≤ 12 * room; omega))
    rw [L _ (by omega), L _ (by omega), L _ (by omega), Nat.zero_add]
  refine ⟨⟨k, BitVec.eq_of_toNat_eq (by rw [r0, q1, BitVec.toNat_ofNat]; omega), ?_⟩, ⟨fun x h _ => ?_, sp, kept⟩⟩
  · rw [sq, r1]
    obtain ⟨h1, h2, h3, ⟨S, o⟩, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, ⟨S, ok_congr (t := ⟨u.t, u.u⟩) (fun i hi => (entry hw t.mem hhi hi).trans (mr.tab .t i hi)) (fun i hi => (entry hw t.mem chi hi).trans (mr.tab .u i hi)) o⟩,
      fun q => hashed_congr (t := ⟨u.t, u.u⟩) (fun i hi => (entry hw t.mem hhi hi).trans (mr.tab .t i hi)) (h4 q), h5, h6, h7⟩
  · have f88 := fp_at (v := v) (off := 88) (by omega)
    have ew := e.wr
    have N {r : Region} (hr : r ∈ v.wr) (h1 : r.base.toNat ≤ x.toNat) (h2 : x.toNat < r.base.toNat + r.len) : False :=
      h r hr (by simp only [Region.Contains]; bv_omega)
    refine (mm_self _ _).symm.trans ((mr.o _ x.isLt ?_).trans (by rw [hm, mm_self]))
    unfold Hid; rw [hq]; dsimp only [lay, World.env, world]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact N (r := ⟨v.sp, q⟩) (by rw [ew]; simp [fr (by omega)]) h1 h2
    · exact N (r := ⟨v.fp 88, 16⟩) (by rw [ew]; simp) (by rw [f88, up]; exact h1) (by rw [f88, up]; exact h2)
    · exact N (r := ⟨hash, w * 65536⟩) (by rw [ew]; simp) h1 h2
    · exact N (r := ⟨chain, w * 65536⟩) (by rw [ew]; simp) h1 h2
    · exact N (r := ⟨seqs, 12 * room⟩) (by rw [ew]; simp) h1 h2
    · omega

/-! ### `HPre` can be met: 15 zeros to search, with empty tables -/
def exMem (p : Nat) : Mem := fun a => match a.toNat - p with
  | 65537 => 0xa0 | 65546 => 0x10 | 65554 => 0x20 | 65562 => 0x30     -- src = 40960, hash = 1048576, chain = 2097152, seqs = 3145728
  | 65592 => 1 | 65600 => 3 | 65608 => 1 | 65616 => 12                -- sn = 1, longest = 3, depth = 1, room = 12; from, si and low are 0
  | _ => 0
theorem ex_zero {p : Nat} (hp : p ≤ 1000) (n : Nat) : ∀ (a : Addr), 1048576 ≤ a.toNat → a.toNat + n ≤ 3145728 → ((exMem p).read a n).toNat = 0 := by
  intro a h1 h2
  rw [mread (n := a.toNat) rfl]
  have : ∀ b, 1048576 ≤ b → b < 3145728 → mm (exMem p) b = 0 := fun b h h' => by
    have e : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
    unfold mm exMem; rw [e]; split <;> first | omega | rfl
  generalize a.toNat = b at *
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [le]; rw [this b h1 (by omega), ih (b + 1) (by omega) (by omega)]; rfl
theorem ex_tabs {p : Nat} (hp : p ≤ 1000) (hw : w = 2 ∨ w = 4) : ∃ S, (tabsOf w (exMem p) 1048576 2097152).Ok S 0 := by
  refine ⟨fun _ => False, fun _ h => h.elim, fun h hh => .inl ?_, fun _ h => h.elim⟩
  have e : ((1048576 : Addr) + BitVec.ofNat 64 (w * h)).toNat = 1048576 + w * h := by rcases hw with rfl | rfl <;> bv_omega
  exact ex_zero hp _ _ (by rw [e]; omega) (by rw [e]; rcases hw with rfl | rfl <;> omega)
end Lz4.HC
