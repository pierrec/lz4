import Lz4.AMD64.Vg
/-! Each step of the machine is some of x86-64's instructions, so what is proved of the first holds of the second. -/
namespace Lz4.AMD64
open VG VG.X86_64
open Lz4.Fast (slt low low_spec xor64 bit upd and_bit)
variable {A : Type} {L : Layout A} {E : Env A} {F : Nat} {v0 v : State} {s : St}

/-! ### Registers -/
theorem reg_inj {a b : N} {r} (h : reg a = some r) (k : reg b = some r) : a = b := by
  cases a <;> simp only [reg, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> cases b <;> first | rfl | (simp [reg] at k)
theorem reg_sp {a : N} {r} (h : reg a = some r) : Reg.rsp ≠ r ∧ Reg.rbp ≠ r := by
  cases a <;> simp only [reg, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide
/-- Nothing is both in a register and in the frame. -/
def Apart (L : Layout A) : Prop := ∀ n r, reg n = some r → L.slot n = none
theorem xmm_inj {a b : V} : xmm a = xmm b ↔ a = b := by cases a <;> cases b <;> simp [xmm]

theorem Rel.set (ap : Apart L) (h : Rel L E F v0 v s) {d r} (hd : reg d = some r) {w : BitVec 64} {n : Nat} (e : w.toNat = n) :
    Rel L E F v0 (v.setReg r w) (s.set d n) := by
  obtain ⟨_, _, _, _, c0, c1, c2, c3⟩ := set_keeps s d n
  refine ⟨fun n' r' h' => ?_, fun x j hj => by rw [c0]; exact h.x x j hj, c1 ▸ h.zf, c2 ▸ h.cf, c3 ▸ h.lt, ?_, ?_, h.mr.same (same_set (ap d r hd) n)⟩
  · rw [St.get_set]; simp only [State.setReg]; split
    · next q => subst q; rw [ite_eq_left (reg_inj h' hd)]; exact e
    · next q => rw [ite_eq_right (fun z => q (by subst z; rw [hd] at h'; exact (Option.some.inj h').symm))]; exact h.g n' r' h'
  · simp only [State.setReg, (reg_sp hd).1, ite_false]; exact h.sp
  · simp only [State.setReg, (reg_sp hd).2, ite_false]; exact h.k
theorem Rel.fl (h : Rel L E F v0 v s) {z c l z' c' o g : Option Bool} (hz : ∀ b, z = some b → z' = some b) (hc : ∀ b, c = some b → c' = some b)
    (hl : ∀ b, l = some b → ∃ f o', g = some f ∧ o = some o' ∧ (f != o') = b) : Rel L E F v0 (v.setFlags c' o z' g) (s.fl z c l) :=
  ⟨fun n r q => (h.g n r q).trans (get_fl ..).symm, fun x j hj => Eq.trans (by cases x <;> rfl) (h.x x j hj), hz, hc, hl, h.sp, h.k, h.mr.same (same_fl z c l)⟩
theorem noL {o g : Option Bool} : ∀ b, (none : Option Bool) = some b → ∃ f o', g = some f ∧ o = some o' ∧ (f != o') = b := fun _ h => by cases h
theorem noF {o : Option Bool} : ∀ b, (none : Option Bool) = some b → o = some b := fun _ h => by cases h
theorem so {a b : Bool} (h : a = b) : ∀ c, some a = some c → some b = some c := by subst h; exact fun _ h => h
theorem Rel.setfl (ap : Apart L) (h : Rel L E F v0 v s) {d r} (hd : reg d = some r) {w : BitVec 64} {n : Nat} {z c l z' c' o g : Option Bool} (e : w.toNat = n)
    (hz : ∀ b, z = some b → z' = some b) (hc : ∀ b, c = some b → c' = some b) (hl : ∀ b, l = some b → ∃ f o', g = some f ∧ o = some o' ∧ (f != o') = b) :
    Rel L E F v0 ((v.setFlags c' o z' g).setReg r w) ((s.set d n).fl z c l) := by
  have : (s.set d n).fl z c l = (s.fl z c l).set d n := by cases d <;> rfl
  rw [this]; exact (h.fl hz hc hl).set ap hd e

theorem Rel.setx (h : Rel L E F v0 v s) (d : V) (v' : State) {f : Nat → VG.Byte} (e : v' = { v with xmm := v'.xmm, ymmHi := v'.ymmHi, zmmHi := v'.zmmHi })
    (hd : ∀ j, j < 16 → f j = (v'.xmm (xmm d)).extractLsb' (8 * j) 8) (ho : ∀ r, r ≠ d → v'.xmm (xmm r) = v.xmm (xmm r)) : Rel L E F v0 v' (s.setx d f) := by
  obtain ⟨c0, c1, c2, c3⟩ := setx_keeps s d f
  have x : ∀ x j, j < 16 → (s.setx d f).getx x j = (v'.xmm (xmm x)).extractLsb' (8 * j) 8 := fun x j hj => by
    rw [St.getx_setx]; split
    · next q => subst q; exact hd j hj
    · next q => rw [ho x q]; exact h.x x j hj
  rw [e]
  exact ⟨fun n r hr => (h.g n r hr).trans (c0 n).symm, x, c1 ▸ h.zf, c2 ▸ h.cf, c3 ▸ h.lt, h.sp, h.k, h.mr.same (same_setx d _)⟩

/-- Memory is all that changes, apart from what is in the frame. -/
theorem Rel.wr (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {a : Addr} {n w : Nat} (e : a.toNat = n) (hw : n + w ≤ 18446744073709551616)
    (u : BitVec (8 * w)) (f : Nat → VG.Byte) (hf : ∀ j, j < w → f j = u.extractLsb' (8 * j) 8) {s' : St}
    (q : (∀ n r, reg n = some r → s'.get n = s.get n) ∧ (∀ x, s'.getx x = s.getx x) ∧ s'.zf = s.zf ∧ s'.cf = s.cf ∧ s'.lt = s.lt)
    (r : Mr L E F (put (mm v.mem) n w f) s') : Rel L E F v0 { v with mem := v.mem.write a w u } s' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := q
  exact ⟨fun n r q => (h.g n r q).trans (e1 n r q).symm, fun x j hj => by rw [e2]; exact h.x x j hj, e3 ▸ h.zf, e4 ▸ h.cf, e5 ▸ h.lt, h.sp, h.k,
    r.congr X fun _ ha => mwrite e hw u f hf ha⟩
theorem mem_keeps {m t u q} {o0 o1 o2} : (∀ n r, reg n = some r → ({ s with m := m, t := t, u := u, q := q, o0 := o0, o1 := o1, o2 := o2 } : St).get n = s.get n) ∧
    (∀ x, ({ s with m := m, t := t, u := u, q := q, o0 := o0, o1 := o1, o2 := o2 } : St).getx x = s.getx x) ∧ s.zf = s.zf ∧ s.cf = s.cf ∧ s.lt = s.lt :=
  ⟨fun n _ _ => by cases n <;> rfl, fun x => by cases x <;> rfl, rfl, rfl, rfl⟩

/-! ### Operands -/
theorem sp_ea (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {k : Nat} (hk : k ≤ L.p + L.na + L.nr) : (v.ea (spOp k)).toNat = F + k := by
  have := h.sp; have := X.top
  simp only [State.ea, spOp, BitVec.toNat_add, BitVec.toNat_ofInt]; omega
theorem ea_eq (h : Rel L E F v0 v s) {a : Ea} {m} (t : Ea.op a = some m) : (v.ea m).toNat = s.ea a := by
  obtain ⟨b, x, d⟩ := a
  simp only [Ea.op, memop, Option.bind_eq_some_iff] at t; obtain ⟨b', hb, t⟩ := t
  have hb := h.g _ _ hb
  cases x with
  | none => cases t; simp only [State.ea, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_ofInt, hb]; omega
  | some x =>
    simp only [Option.map_eq_some_iff] at t; obtain ⟨x', hx, rfl⟩ := t
    have hx := h.g _ _ hx
    simp only [State.ea, St.ea, St.idx, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_mul, hb, hx, BitVec.toNat_ofNat]; omega
theorem imm_eq {n : Nat} (hn : n < 2147483648) : ((BitVec.ofNat 32 n).signExtend 64).toNat = n := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat]
  rw [ite_eq_right (by simp; omega)]; omega
theorem opd_eq (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {x : Opd} {y} (e : opd L x = some y) : ∃ w, readSrc v y = some w ∧ w.toNat = s.src x := by
  cases x with
  | r a =>
    simp only [opd] at e; split at e
    · next r hr => cases e; exact ⟨_, rfl, h.g _ _ hr⟩
    · simp only [Option.map_eq_some_iff] at e; obtain ⟨k, hk, rfl⟩ := e
      have := X.l.slot _ _ hk; have := X.l.pq; have := X.top
      have e := sp_ea X h (k := k) (by omega)
      have p : InRegions (v.rd ++ v.wr) (v.ea (spOp k)) 8 := in_app (in_reg (h.k.2.1 ▸ X.rfr (by omega)) e (by omega) (by omega) (by omega))
      refine ⟨_, by simp only [readSrc, State.load64, p, ite_true]; rfl, ?_⟩
      have r := (mread (m := v.mem) e 8).trans (h.mr.sl _ _ hk)
      have l := le_lt (mm v.mem) (F + k) 8; rw [h.mr.sl _ _ hk] at l
      simp only [Mem.readW, BitVec.toNat_setWidth]; rw [r]; dsimp only [St.src]; omega
  | i n =>
    simp only [opd] at e; split at e
    · next hn => cases e; exact ⟨_, rfl, imm_eq hn⟩
    · split at e
      · next hn => cases e; subst hn; exact ⟨_, rfl, show ((0xfffffff8#32).signExtend 64).toNat = 18446744073709551608 by decide⟩
      · cases e

/-- A store in the frame. -/
theorem slot_put (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {d k} (hd : reg d = none) (hk : L.slot d = some k) {w : BitVec 64} {n : Nat} (g : w.toNat = n) :
    ∃ v', v.store64 (v.ea (spOp k)) w = some v' ∧ Rel L E F v0 v' (s.set d n) := by
  have := X.l.slot _ _ hk; have := X.l.pq; have := X.top
  have e := sp_ea X h (k := k) (by omega)
  have p : InRegions v.wr (v.ea (spOp k)) 8 := in_reg (h.k.2.1 ▸ X.rfr (by omega)) e (by omega) (by omega) (by omega)
  obtain ⟨_, _, _, _, c0, c1, c2, c3⟩ := set_keeps s d n
  refine ⟨_, by simp only [State.store64, p, ite_true]; rfl, h.wr X e (by omega) _ _ (ext_of (k := n) (by simp only [BitVec.toNat_setWidth, g]))
    ⟨fun n q hq => ?_, c0, c1, c2, c3⟩ (h.mr.slot X hk (by rw [← g]; exact BitVec.isLt _))⟩
  rw [St.get_set, ite_eq_right (fun z => by subst z; rw [hd] at hq; cases hq)]

/-! ### Flags -/
theorem beq_zero (r : BitVec 64) : (r == 0) = decide (r.toNat = 0) := by
  by_cases h : r = 0
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, eq_comm, decide_eq_false_iff_not]
    exact fun e => h (BitVec.eq_of_toNat_eq e)
/-- SF ≠ OF after a comparison is "less than, signed". -/
theorem slt_nat (x y : Nat) (ha : x < 18446744073709551616) (hb : y < 18446744073709551616) :
   (decide (9223372036854775808 ≤ (18446744073709551616 - y + x) % 18446744073709551616) !=
     (decide (9223372036854775808 ≤ x) != decide (9223372036854775808 ≤ y) &&
       decide (9223372036854775808 ≤ (18446744073709551616 - y + x) % 18446744073709551616) != decide (9223372036854775808 ≤ x))) =
   decide ((x + 9223372036854775808) % 18446744073709551616 < (y + 9223372036854775808) % 18446744073709551616) := by
  generalize h1 : decide (9223372036854775808 ≤ x) = p1
  generalize h2 : decide (9223372036854775808 ≤ y) = p2
  generalize h3 : decide (9223372036854775808 ≤ (18446744073709551616 - y + x) % 18446744073709551616) = p3
  generalize h4 : decide ((x + 9223372036854775808) % 18446744073709551616 < (y + 9223372036854775808) % 18446744073709551616) = p4
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> first
    | rfl
    | (exfalso; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4; omega)
theorem less_flags (a b : BitVec 64) : ((a - b).msb != subOverflow a b (a - b)) = less a.toNat b.toNat := by
  unfold less; rw [less'.2]; unfold slt subOverflow
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.toNat_sub]
  exact slt_nat _ _ a.isLt b.isLt
theorem sub_z (a b : BitVec 64) : ((a - b) == 0) = decide (a.toNat = b.toNat) := by
  have b1 := a.isLt; have b2 := b.isLt
  rw [beq_zero, BitVec.toNat_sub]; congr 1; apply propext; omega
theorem sub_z32 (a b : BitVec 32) : ((a - b) == 0) = decide (a.toNat = b.toNat) := by
  have b1 := a.isLt; have b2 := b.isLt
  by_cases e : a = b
  · subst e; simp
  · rw [beq_eq_false_iff_ne.mpr (fun z => e (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat z; rw [BitVec.toNat_sub, show (0 : BitVec 32).toNat = 0 from rfl] at this; omega))),
      decide_eq_false (fun z => e (BitVec.eq_of_toNat_eq z))]
theorem sub_eq {a w : BitVec 64} {x n : Nat} (g : a.toNat = x) (e : w.toNat = n) : (a - w).toNat = subv x n := by
  have b1 := a.isLt; have b2 := w.isLt
  rw [BitVec.toNat_sub, ← g, ← e]; dsimp only [subv]; omega
theorem ltf {a w : BitVec 64} {x n : Nat} (g : a.toNat = x) (e : w.toNat = n) : ∀ b, some (less x n) = some b →
    ∃ f o, some (a - w).msb = some f ∧ some (subOverflow a w (a - w)) = some o ∧ (f != o) = b := by
  intro b hb; cases hb; exact ⟨_, _, rfl, rfl, by rw [less_flags, g, e]⟩

theorem cond (h : Rel L E F v0 v s) {k : CC} {b} (e : holds s k = some b) : eval (cc k) v = some b := by
  have hz := h.zf; have hc := h.cf; have hl := h.lt
  cases k <;> simp only [holds, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
  case e => exact hz _ e
  case ne => obtain ⟨z, e, rfl⟩ := e; simp [cc, eval, hz _ e]
  case b => exact hc _ e
  case ae => obtain ⟨z, e, rfl⟩ := e; simp [cc, eval, hc _ e]
  case a | be => obtain ⟨c, e, z, e', rfl⟩ := e; simp [cc, eval, hc _ e, hz _ e']
  case l => obtain ⟨f, o, e1, e2, rfl⟩ := hl _ e; simp [cc, eval, e1, e2]
  case ge => obtain ⟨c, e, rfl⟩ := e; obtain ⟨f, o, e1, e2, rfl⟩ := hl _ e; simp only [cc, eval, e1, e2, Option.bind_some, Option.map_some]; cases f <;> cases o <;> rfl
  case g | le =>
    obtain ⟨c, e, z, e', rfl⟩ := e; obtain ⟨f, o, e1, e2, rfl⟩ := hl _ e
    simp only [cc, eval, hz _ e', e1, e2, Option.bind_some, Option.map_some]; cases f <;> cases o <;> cases z <;> rfl

/-! ### Memory -/
theorem ldS (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {a : Addr} {n w : Nat} (e : a.toNat = n) (o : E.rd n w) :
    InRegions (v.rd ++ v.wr) a w ∧ (v.mem.read a w).toNat = le s.m n w := by
  obtain ⟨b, p, q⟩ := X.load n w o
  exact ⟨by rw [h.k.1, h.k.2.1]; exact p a e, (mread e w).trans (le_congr fun j hj => h.mr.o _ (by omega) (q j hj))⟩
theorem stD (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {a : Addr} {n w : Nat} (e : a.toNat = n) (o : E.wr n w) :
    InRegions v.wr a w ∧ n + w ≤ 18446744073709551616 := by
  obtain ⟨b, p, _⟩ := X.store n w o
  exact ⟨by rw [h.k.2.1]; exact p a e, by omega⟩
/-- Entry `q` of a table. -/
theorem tab_ea (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {k : Tb} {b q : N} {m} (t : memop b (some q) (E.size k) 0 = some m) (o1 : s.get b = E.base k)
    (o2 : s.get q < E.len k) : (v.ea m).toNat = E.base k + E.size k * s.get q ∧ E.base k + E.size k * s.get q + E.size k ≤ E.base k + E.size k * E.len k := by
  simp only [memop, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨b', hb, q', hq, rfl⟩ := t
  have hb := h.g _ _ hb; have hq := h.g _ _ hq; have := X.cell o2; have := X.thi k
  refine ⟨?_, by omega⟩
  simp only [State.ea, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_mul, hb, hq, o1, BitVec.toNat_ofNat]
  rcases X.size k with w | w <;> rw [w] at this ⊢ <;> omega

theorem byte_rd {a : Addr} : (v.mem.read a 1).toNat = (v.mem a).toNat := by rw [mread rfl 1]; simp only [le, mm_self]; omega
theorem set_self (s : St) (d : N) : s.set d (s.get d) = s := by cases d <;> rfl
theorem set_comm (s : St) {d w : N} (h : d ≠ w) (a b : Nat) : (s.set w a).set d b = (s.set d b).set w a := by
  cases d <;> cases w <;> first | rfl | exact absurd rfl h
theorem set_fl (s : St) (d : N) (n : Nat) (a b c) : (s.fl a b c).set d n = (s.set d n).fl a b c := by cases d <;> rfl
theorem one {j : VI} {v' : State} {s' : St} (e : vexec j v = some v') (r : Rel L E F v0 v' s') : ∃ v', cpu.execs [j] v = some v' ∧ Rel L E F v0 v' s' :=
  ⟨v', by simp only [Cpu.execs, e, Option.bind_some], r⟩
theorem g32 (h : Rel L E F v0 v s) {n r} (q : reg n = some r) : ((v.gpr r).setWidth 32).toNat = s.get n % 4294967296 := by rw [BitVec.toNat_setWidth, h.g n r q]

theorem alu_eq (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {o d a x j} (t : alu L o d a x = some j) :
    ∃ r y w, d = a ∧ reg d = some r ∧ readSrc v y = some w ∧ w.toNat = s.src x ∧ j = [.vg (.alu o r y)] := by
  simp only [alu] at t; split at t
  · next q =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, y, hy, rfl⟩ := t
    obtain ⟨w, e1, e2⟩ := opd_eq X h hy
    exact ⟨r, y, w, q, hr, e1, e2, rfl⟩
  · cases t
theorem shift_eq {i : Reg → Instr} {lim d a n j} (t : shift i lim d a n = some j) : ∃ r, d = a ∧ (1 ≤ n ∧ n < lim) ∧ reg d = some r ∧ j = [.vg (i r)] := by
  simp only [shift] at t; split at t
  · next q => simp only [Option.map_eq_some_iff] at t; obtain ⟨r, hr, rfl⟩ := t; exact ⟨r, q.1, q.2, hr, rfl⟩
  · cases t
theorem two_eq {i d a j} (t : two d a i = some j) : ∃ r q, reg d = some r ∧ reg a = some q ∧ j = [i r q] := by
  simp only [two, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, q, hq, rfl⟩ := t; exact ⟨r, q, hr, hq, rfl⟩

theorem sub_link (ap : Apart L) (h : Rel L E F v0 v s) {a r} (hr : reg a = some r) {w : BitVec 64} {n : Nat} (e : w.toNat = n) :
    Rel L E F v0 ((arithFlags v (v.gpr r - w) ((v.gpr r).toNat < w.toNat) (subOverflow (v.gpr r) w (v.gpr r - w))).setReg r (v.gpr r - w))
      (cmpfl (s.set a (subv (s.get a) n)) (s.get a) n) :=
  h.setfl ap hr (sub_eq (h.g _ _ hr) e) (so (by rw [sub_z, h.g _ _ hr, e])) (so (by rw [h.g _ _ hr, e])) (ltf (h.g _ _ hr) e)
theorem cmp_link (h : Rel L E F v0 v s) {a r} (hr : reg a = some r) {w : BitVec 64} {n : Nat} (e : w.toNat = n) :
    Rel L E F v0 (arithFlags v (v.gpr r - w) ((v.gpr r).toNat < w.toNat) (subOverflow (v.gpr r) w (v.gpr r - w))) (cmpfl s (s.get a) n) :=
  h.fl (so (by rw [sub_z, h.g _ _ hr, e])) (so (by rw [h.g _ _ hr, e])) (ltf (h.g _ _ hr) e)
/-- `BTS`. -/
theorem bts_link (ap : Apart L) (h : Rel L E F v0 v s) {w q r p} (hw : reg w = some r) (hq : reg q = some p) :
    ∃ v', vexec (bts r p) v = some v' ∧ v'.cf = some ((s.get w).testBit (s.get q % 32)) ∧ (∀ x, x ≠ r → v'.gpr x = v.gpr x) ∧
      Rel L E F v0 v' ((s.set w ((s.get w ||| bit (s.get q)) % 4294967296)).fl none none none) := by
  have g := h.g _ _ hw; have g2 := h.g _ _ hq
  have km : s.get q % 32 < 32 := Nat.mod_lt _ (by decide)
  refine ⟨_, rfl, ?_, fun x hx => by simp only [execBts32, State.setReg32, State.setReg, State.setFlags, hx, ite_false], h.setfl ap hw ?_ noF noF noL⟩
  · simp only [execBts32, State.setReg32, State.setReg, State.setFlags]
    rw [BitVec.getLsbD_setWidth, g2, decide_eq_true km, Bool.true_and, ← g]; rfl
  · simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft, g, g2, bit]
    rw [show BitVec.toNat (1 : BitVec 32) = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul, show 4294967296 = 2 ^ 32 from rfl, ← Nat.or_mod_two_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

/-! ### Wide copies -/
theorem halves (u : BitVec 256) : (u.extractLsb' 128 128 ++ u.extractLsb' 0 128 : BitVec 256) = u := by
  ext i hi
  rw [BitVec.getElem_append]; split
  · simp only [BitVec.getElem_extractLsb', Nat.zero_add]; exact BitVec.getLsbD_eq_getElem hi
  · simp only [BitVec.getElem_extractLsb']; rw [show 128 + (i - 128) = i by omega]; exact BitVec.getLsbD_eq_getElem hi
theorem low_half (u : BitVec 256) {j : Nat} (hj : j < 16) : (u.extractLsb' 0 128).extractLsb' (8 * j) 8 = u.extractLsb' (8 * j) 8 := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', Nat.zero_add, show 8 * j + i < 128 by omega, decide_true, Bool.true_and]
theorem at_ea {b : N} {r : Reg} (h : Rel L E F v0 v s) (hb : reg b = some r) {k : Nat} (hk : s.get b + k ≤ 281474976710656) :
    (v.ea ⟨r, none, 1, (k : Int)⟩).toNat = s.get b + k := by
  have := h.g _ _ hb; simp only [State.ea, BitVec.toNat_add, BitVec.toNat_ofInt, this]; omega
/-- A load of 32 bytes. -/
theorem ldy (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) (d : V) {m : MemOp} {n : Nat} (e : (v.ea m).toNat = n) (o : E.rd n 32) :
    ∃ v', vexec (.vg (.vmovdquLoad .l256 (xmm d) m)) v = some v' ∧ Rel L E F v0 v' (s.setx d fun j => s.m (n + j)) ∧ v'.gpr = v.gpr ∧
      (∀ j, j < 32 → s.m (n + j) = (v'.ymm (xmm d)).extractLsb' (8 * j) 8) ∧ ∀ x, x ≠ d → v'.ymm (xmm x) = v.ymm (xmm x) := by
  obtain ⟨p, _⟩ := ldS X h e o
  obtain ⟨_, _, q⟩ := X.load _ _ o
  have b : ∀ j, j < 32 → s.m (n + j) = (v.mem.readW (v.ea m) 256).extractLsb' (8 * j) 8 := fun j hj => by
    have q' := read_byte v.mem (v.ea m) hj
    simp only [Mem.readW, BitVec.setWidth_eq]; rw [q', ofNat_at e]
    exact (h.mr.o _ (by omega) (q j hj)).symm
  generalize hu : v.mem.readW (v.ea m) 256 = u at b
  refine ⟨v.setV .l256 (xmm d) (u.extractLsb' 0 128) (u.extractLsb' 128 128), by simp only [vexec, exec, State.load256, p, ite_true, hu, Option.map_some],
    h.setx d _ rfl (fun j hj => ?_) (fun r hr => ?_), rfl, fun j hj => ?_, fun x hx => ?_⟩
  · simp only [State.setV, ite_true]; rw [low_half _ hj]; exact b j (by omega)
  · simp only [State.setV, xmm_inj, hr, ite_false]
  · simp only [State.ymm, State.setV, ite_true]; rw [halves]; exact b j hj
  · simp only [State.ymm, State.setV, xmm_inj, hx, ite_false]
/-- A store of 32. -/
theorem sty (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) (x : V) {m : MemOp} {n : Nat} {f : Nat → VG.Byte} (e : (v.ea m).toNat = n) (o : E.wr n 32)
    (hf : ∀ j, j < 32 → f j = (v.ymm (xmm x)).extractLsb' (8 * j) 8) :
    ∃ v', vexec (.vg (.vmovdquStore .l256 m (xmm x))) v = some v' ∧ Rel L E F v0 v' { s with m := put s.m n 32 f } ∧ v'.gpr = v.gpr ∧ ∀ x, v'.ymm x = v.ymm x := by
  obtain ⟨p, hw⟩ := stD X h e o
  refine ⟨_, by simp only [vexec, exec, State.store256, p, ite_true]; rfl, h.wr X e hw _ f (fun j hj => ?_) mem_keeps (h.mr.dst X o), rfl, fun _ => rfl⟩
  simp only [BitVec.setWidth_eq]; exact hf j hj
theorem sim_copy64 (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {d r} (o : ok E s (.copy64 d r)) {j} (t : trans L E.size E.feat (.copy64 d r) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel L E F v0 v' (next E s (.copy64 d r)) := by
  simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨d', hd, r', hr, rfl⟩ := t
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := o
  have b2 := (X.load _ _ o2).1; have b4 := (X.store _ _ o4).1
  obtain ⟨v1, e1, h1, g1, y1, _⟩ := ldy X h .x0 (at_ea (k := 0) h hr (by omega)) o1
  have k1 := (setx_keeps s .x0 fun j => s.m (s.get r + 0 + j)).1
  obtain ⟨v2, e2, h2, g2, y2, z2⟩ := ldy X h1 .x1 ((at_ea (k := 32) h1 hr (by rw [k1]; omega)).trans (by rw [k1])) o2
  have a3 : (v2.ea ⟨d', none, 1, ((0 : Nat) : Int)⟩).toNat = s.get d := by
    have := at_ea (k := 0) h hd (by omega); simpa only [State.ea, g2, g1, Nat.add_zero] using this
  obtain ⟨v3, e3, h3, g3, z3⟩ := sty X h2 .x0 (f := fun j => s.m (s.get r + j)) a3 o3 (fun j hj => by rw [z2 _ (by decide)]; exact y1 j hj)
  have a4 : (v3.ea ⟨d', none, 1, ((32 : Nat) : Int)⟩).toNat = s.get d + 32 := by
    have := at_ea (k := 32) h hd (by omega); simpa only [State.ea, g3, g2, g1] using this
  obtain ⟨v4, e4, h4, _, _⟩ := sty X h3 .x1 (f := fun j => s.m (s.get r + 32 + j)) a4 o4 (fun j hj => by rw [z3]; exact y2 j hj)
  exact ⟨v4, by
    simp only [Cpu.execs]
    exact Option.bind_eq_some_iff.2 ⟨v1, e1, Option.bind_eq_some_iff.2 ⟨v2, e2, Option.bind_eq_some_iff.2 ⟨v3, e3, Option.bind_eq_some_iff.2 ⟨v4, e4, rfl⟩⟩⟩⟩, h4⟩
theorem sim_splat (h : Rel L E F v0 v s) {r} {j} (t : trans L E.size E.feat (.splat r) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel L E F v0 v' (next E s (.splat r)) := by
  obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 t
  have g := h.g _ _ hr
  let w : BitVec 128 := v.gpr r' ++ v.gpr r'
  have b : ∀ j, j < 16 → byteOf (s.get r) (j % 8) = w.extractLsb' (8 * j) 8 := fun j hj => by
    rw [byteOf_ext g]; ext i hi
    simp only [w, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    by_cases c : j < 8
    · rw [ite_eq_left (by omega), Nat.mod_eq_of_lt c]
    · rw [ite_eq_right (by omega), show 8 * (j % 8) + i = 8 * j + i - 64 by omega]
  have q : qword ((0 : BitVec 64) ++ v.gpr r' : BitVec 128) 0 = v.gpr r' := by
    unfold qword; ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]; rw [ite_eq_left (by omega), show 64 * 0 + i = i by omega]; exact BitVec.getLsbD_eq_getElem hi
  have st : ∀ {u : State} {s'} (d : V), Rel L E F v0 u s' → Rel L E F v0 (u.setXmm (xmm d) w) (s'.setx d fun j => byteOf (s.get r) (j % 8)) := fun d h =>
    h.setx d _ rfl (fun j hj => by simp only [State.setXmm, ite_true]; exact b j hj) fun x hx => by simp only [State.setXmm, xmm_inj, hx, ite_false]
  refine ⟨_, ?_, st .x3 (st .x2 (st .x1 (st .x0 h)))⟩
  simp only [Cpu.execs, vexec, exec, Option.bind_some, XOp.exec, XBinOp.eval, State.setXmm, ite_true, q]
  congr 2; funext x; cases x <;> rfl

/-- `BSRQ` finds the highest bit set, and 63 less that is how many are clear above it. -/
theorem bsr_clz {x : BitVec 64} (h : ¬ x = 0) : ((63 - x.clz) ^^^ (63 : BitVec 32).signExtend 64) = x.clz := by
  have a : ∀ i : Fin 64, (63 - BitVec.ofNat 64 i.val) ^^^ (63 : BitVec 32).signExtend 64 = BitVec.ofNat 64 i.val := by decide
  have l : x.clz.toNat < 64 := by have := BitVec.lt_def.1 (BitVec.clz_lt_iff_ne_zero.2 h); simpa using this
  have := a ⟨x.clz.toNat, l⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

/-- **The link.** What `next` says of an allowed step is what Verified Garbage's `exec` does, without a fault. -/
theorem sim (ap : Apart L) (X : Fx L E F v0.rd v0.wr) (h : Rel L E F v0 v s) {i : Op A} (o : ok E s i) {j} (t : trans L E.size E.feat i = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel L E F v0 v' (next E s i) := by
  have tp := X.top; have pq := X.l.pq
  cases i with
  | mov d x =>
    cases x with
    | i n =>
      simp only [trans] at t; split at t
      · next r hr =>
        split at t
        · next hn =>
          cases t; refine one rfl (h.set ap hr ?_)
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; dsimp only [St.src]; omega
        · split at t
          · next hn => cases t; exact one rfl (h.set ap hr (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn))
          · cases t
      · next hd =>
        split at t
        · next hn =>
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 t
          obtain ⟨_, e, r⟩ := slot_put X h hd hk (imm_eq hn); exact one e r
        · cases t
    | r a =>
      simp only [trans] at t; split at t
      · next r hr =>
        simp only [Option.map_eq_some_iff] at t; obtain ⟨y, hy, rfl⟩ := t
        obtain ⟨w, e1, e2⟩ := opd_eq X h hy
        exact one (by simp only [vexec, exec, e1]; rfl) (h.set ap hr e2)
      · next hd =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨k, hk, r, hr, rfl⟩ := t
        obtain ⟨_, e, r⟩ := slot_put X h hd hk (h.g _ _ hr); exact one e r
  | lea d a =>
    simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, m, hm, rfl⟩ := t
    refine one rfl ?_
    have := (h.set ap hr (ea_eq h hm)).fl (z := none) (c := none) (l := none) (z' := v.zf) (c' := v.cf) (o := v.of) (g := v.sf) noF noF noL
    exact this
  | zero d =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨r, hr, rfl⟩ := t
    exact one (by simp only [vexec, exec, execAlu, readSrc, Option.bind_some]; rfl) (h.setfl ap hr (by rw [BitVec.xor_self]; rfl) noF noF noL)
  | dec d =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨r, hr, rfl⟩ := t
    have g := h.g _ _ hr; have b1 := (v.gpr r).isLt
    have q : (v.gpr r - 1).toNat = subv (s.get d) 1 := sub_eq g rfl
    refine one rfl (h.setfl ap hr q (so ?_) noF noL)
    rw [beq_zero, q, ← g]; congr 1; apply propext; dsimp only [subv]; omega
  | inc d =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 t
    exact one rfl (h.setfl ap hr (by rw [BitVec.toNat_add, h.g _ _ hr]; rfl) noF noF noL)
  | add d a x =>
    obtain ⟨r, y, w, rfl, hr, e1, e2, rfl⟩ := alu_eq X h t
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl) (h.setfl ap hr (by rw [BitVec.toNat_add, h.g _ _ hr, e2]) noF noF noL)
  | sub d a x =>
    obtain ⟨r, y, w, rfl, hr, e1, e2, rfl⟩ := alu_eq X h t
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl) (h.setfl ap hr (sub_eq (h.g _ _ hr) e2) noF noF noL)
  | subs d a x =>
    obtain ⟨r, y, w, rfl, hr, e1, e2, rfl⟩ := alu_eq X h t
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]) (sub_link ap h hr e2)
  | and d a n =>
    obtain ⟨r, y, w, rfl, hr, e1, e2, rfl⟩ := alu_eq X h t
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl) (h.setfl ap hr (by rw [BitVec.toNat_and, h.g _ _ hr, e2]) noF noF noL)
  | ands d a n =>
    obtain ⟨r, y, w, rfl, hr, e1, e2, rfl⟩ := alu_eq X h t
    have q : (v.gpr r &&& w).toNat = s.get d &&& n := by rw [BitVec.toNat_and, h.g _ _ hr, e2]
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl) (h.setfl ap hr q (so (by rw [beq_zero, q])) noF noL)
  | or d a x =>
    obtain ⟨r, y, w, rfl, hr, e1, e2, rfl⟩ := alu_eq X h t
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl) (h.setfl ap hr (by rw [BitVec.toNat_or, h.g _ _ hr, e2]) noF noF noL)
  | mul d a b =>
    simp only [trans] at t; split at t
    · next q =>
      subst q; obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      refine one rfl (h.setfl ap hr ?_ noF noF noL)
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.toNat_mul, h.g _ _ hr, h.g _ _ hq, mul64]
    · cases t
  | shl d a n =>
    obtain ⟨r, rfl, hn, hr, rfl⟩ := shift_eq t
    refine one (by simp only [vexec, exec, execShift, show 1 ≤ n ∧ n ≤ 63 by omega, and_self, ite_true]; rfl) (h.setfl ap hr ?_ noF noF noL)
    rw [BitVec.toNat_shiftLeft, h.g _ _ hr, shl64, Nat.mod_eq_of_lt (show n < 64 by omega)]
  | shr d a n =>
    obtain ⟨r, rfl, hn, hr, rfl⟩ := shift_eq t
    refine one (by simp only [vexec, exec, execShift, show 1 ≤ n ∧ n ≤ 63 by omega, and_self, ite_true]; rfl) (h.setfl ap hr ?_ noF noF noL)
    rw [BitVec.toNat_ushiftRight, h.g _ _ hr, Nat.shiftRight_eq_div_pow]
  | mulw d a b =>
    simp only [trans] at t; split at t
    · next q =>
      subst q; obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      refine one rfl (h.setfl ap hr ?_ noF noF noL)
      have e : mul32 (s.get d) (s.get b) = s.get d % 4294967296 * (s.get b % 4294967296) % 4294967296 := mulw'.2 _ _
      rw [BitVec.toNat_setWidth, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.toNat_mul, g32 h hr, g32 h hq, e]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    · cases t
  | shrw d a n =>
    obtain ⟨r, rfl, hn, hr, rfl⟩ := shift_eq t
    refine one (by simp only [vexec, exec, execShift32, show 1 ≤ n ∧ n ≤ 31 by omega, and_self, ite_true]; rfl) (h.setfl ap hr ?_ noF noF noL)
    have e : shr32 (s.get d) n = s.get d % 4294967296 / 2 ^ n := shrw'.2 _ _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, g32 h hr, e, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega))
  | rolw d a n =>
    simp only [trans] at t; split at t
    · next n1 =>
      obtain ⟨r, rfl, hn, hr, rfl⟩ := shift_eq t
      refine one (by simp only [vexec, exec, execShift32, show 1 ≤ n ∧ n ≤ 31 by omega, and_self, ite_true]; rfl) (h.setfl ap hr ?_ noF noF noL)
      rw [BitVec.toNat_setWidth, rol_eq n1 (by omega), g32 h hr, show rol32 (s.get d) n = _ from rolw'.2 _ _, show rol32 (s.get d % 4294967296) n = _ from rolw'.2 _ _, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    · cases t
  | uxtw d a =>
    obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
    refine one rfl (h.set ap hr ?_)
    rw [BitVec.toNat_setWidth, g32 h hq, lo32_eq]; omega
  | uxth d a =>
    obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
    refine one rfl (h.set ap hr ?_)
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h.g _ _ hq]; omega
  | ctz d =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨r, hr, rfl⟩ := t
    have g := h.g _ _ hr
    have nz : ¬ v.gpr r = 0 := fun e => o (by rw [← g, e]; rfl)
    refine one (by simp only [vexec, exec, execBitScan, nz, ite_false]; rfl) (h.setfl ap hr ?_ noF noF noL)
    rw [ctz_low (by rw [g]; exact o), g]
  | clz d =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 t
    have g := h.g _ _ hr
    have nz : ¬ v.gpr r = 0 := fun e => o (by rw [← g, e]; rfl)
    have h1 := h.setfl ap hr (w := 63 - (v.gpr r).clz) (z := none) (c := none) (l := none) (z' := some false) (c' := none) (o := none) (g := none) rfl noF noF noL
    have h2 : ∃ v', vexec (.vg (.alu .xor r (.imm 63))) ((v.setFlags none none (some false) none).setReg r (63 - (v.gpr r).clz)) = some v' ∧ Rel L E F v0 v' _ :=
      ⟨_, rfl, h1.setfl ap hr (n := high (s.get d)) (z := none) (c := none) (l := none) (by
        rw [← g, ← clz_high]; exact congrArg BitVec.toNat (by simp only [State.setReg, ite_true]; exact bsr_clz nz)) noF noF noL⟩
    obtain ⟨v', e, h2⟩ := h2
    refine ⟨v', ?_, by have q : next E s (.clz d) = ((((s.set d (63 - (v.gpr r).clz).toNat).fl none none none).set d (high (s.get d))).fl none none none) := by cases d <;> rfl
                       rw [q]; exact h2⟩
    simp only [Cpu.execs, show vexec (.vg (.bitScan .bsr r r)) v = some ((v.setFlags none none (some false) none).setReg r (63 - (v.gpr r).clz)) by
      simp only [vexec, exec, execBitScan, nz, ite_false], Option.bind_some, e]
  | cmp a x =>
    obtain ⟨r, y, w, _, hr, e1, e2, rfl⟩ := alu_eq X h t
    exact one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]) (cmp_link h hr e2)
  | cmpw a b =>
    obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
    refine one (by simp only [vexec, exec, execAlu32, readSrc32, Option.bind_some]; rfl) (h.fl (so ?_) noF noL)
    rw [sub_z32, g32 h hr, g32 h hq]
  | cmpm a m =>
    simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, y, hy, rfl⟩ := t
    obtain ⟨p, e⟩ := ldS X h (ea_eq h hy) o
    refine one (by simp only [vexec, exec, execAlu32, readSrc32, State.load32, p, ite_true, Option.bind_some]; rfl) (h.fl (so ?_) noF noL)
    have l := le_lt s.m (s.ea m) 4
    rw [sub_z32, g32 h hr]; simp only [Mem.readW, BitVec.toNat_setWidth]; rw [e, Nat.mod_eq_of_lt l]
  | test a =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨r, hr, rfl⟩ := t
    refine one (by simp only [vexec, exec, execAlu, readSrc, Option.bind_some]; rfl) (h.fl (so ?_) noF noL)
    rw [beq_zero, BitVec.and_self, h.g _ _ hr]
  | tst a x =>
    obtain ⟨r, y, w, _, hr, e1, e2, rfl⟩ := alu_eq X h t
    refine one (by simp only [vexec, exec, execAlu, e1, Option.bind_some]; rfl) (h.fl (so ?_) noF noL)
    rw [beq_zero, BitVec.toNat_and, h.g _ _ hr, e2, Nat.and_comm]
  | feat f => cases t; exact one rfl (h.fl (fun _ q => q) noF noL)
  | splat => exact sim_splat h t
  | copy64 => exact sim_copy64 X h o t
  | vzeroupper => cases t; exact one rfl ⟨h.g, h.x, h.zf, h.cf, h.lt, h.sp, h.k, h.mr⟩
  | prefetchw => cases t; exact one rfl h
  | csel c d a b =>
    simp only [trans] at t; split at t
    · next q =>
      subst q; obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 o
      refine one (by simp only [vexec, exec, execCmov, readSrc, Option.bind_some, cond h hb, Option.map_some]; rfl) ?_
      simp only [next, hb]; cases b
      · simp only [Bool.false_eq_true, ite_false]; rw [set_self]; exact h
      · simp only [ite_true]; exact h.set ap hr (h.g _ _ hq)
    · cases t
  | ld w d a =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, m, hm, t⟩ := t
    obtain ⟨p, e⟩ := ldS X h (ea_eq h hm) o
    have l := le_lt s.m (s.ea a) w
    split at t <;> cases t <;>
      refine one (by simp only [vexec, exec, readSrc, readSrc32, State.load8, State.load16, State.load32, State.load64, p, ite_true]; rfl) (h.set ap hr ?_) <;>
      simp only [Mem.readW, BitVec.toNat_setWidth] <;> first | (rw [e]; omega) | (rw [← byte_rd, e]; omega)
  | st w a x =>
    cases x with
    | r x =>
      simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, m, hm, t⟩ := t
      have e := ea_eq h hm
      obtain ⟨p, hw⟩ := stD X h e o
      have g := h.g _ _ hr
      split at t <;> cases t <;>
        refine one (by simp only [vexec, exec, State.store8, State.store16, State.store32, State.store64, p, ite_true]; rfl)
          (h.wr X e hw _ _ (ext_of (k := s.get x) ?_) mem_keeps (h.mr.dst X o)) <;>
        simp only [BitVec.toNat_setWidth, g] <;> omega
    | i n =>
      simp only [trans] at t; split at t
      · next hn =>
        obtain ⟨rfl, hn⟩ := hn; simp only [Option.map_eq_some_iff] at t; obtain ⟨m, hm, rfl⟩ := t
        have e := ea_eq h hm
        obtain ⟨p, hw⟩ := stD X h e o
        refine one (by simp only [vexec, exec, State.store8, p, ite_true]; rfl) (h.wr X e hw _ _ (ext_of (k := n) ?_) mem_keeps (h.mr.dst X o))
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · cases t
  | xorm d a =>
    simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, m, hm, rfl⟩ := t
    obtain ⟨p, e⟩ := ldS X h (ea_eq h hm) o
    have l := le_lt s.m (s.ea a) 8
    have r' : (v.mem.readW (v.ea m) 64).toNat = le s.m (s.ea a) 8 := by simp only [Mem.readW, BitVec.toNat_setWidth]; rw [e, Nat.mod_eq_of_lt l]
    refine one (by simp only [vexec, exec, execAlu, readSrc, State.load64, p, ite_true, Option.bind_some]; rfl) (h.setfl ap hr ?_ (so ?_) noF noL)
    · rw [BitVec.toNat_xor, h.g _ _ hr, r', xor64]
    · rw [beq_zero, BitVec.toNat_xor, h.g _ _ hr, r']; congr 1; apply propext
      exact ⟨fun e => by rw [e, Nat.xor_self], fun e => Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) e; simpa using this⟩
  | ldx d a =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨m, hm, rfl⟩ := t
    have e := ea_eq h hm
    have p := (ldS X h e o).1
    obtain ⟨b, _, q⟩ := X.load _ _ o
    refine one (by simp only [vexec, exec, State.load128, p, ite_true]; rfl) (h.setx d _ rfl (fun j hj => ?_) fun x hx => by simp only [State.setXmm, xmm_inj, hx, ite_false])
    have q' := read_byte v.mem (v.ea m) hj
    simp only [State.setXmm, ite_true, Mem.readW, BitVec.setWidth_eq]; rw [q', ofNat_at e]
    exact (h.mr.o _ (by omega) (q j hj)).symm
  | stx a x =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨m, hm, rfl⟩ := t
    have e := ea_eq h hm
    obtain ⟨p, hw⟩ := stD X h e o
    refine one (by simp only [vexec, exec, State.store128, p, ite_true]; rfl) (h.wr X e hw _ _ (fun j hj => ?_) mem_keeps (h.mr.dst X o))
    simp only [BitVec.setWidth_eq]; exact h.x x j hj
  | ldx2 | stx2 => cases t
  | tget k d b q =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, m, hm, t⟩ := t
    obtain ⟨e, i⟩ := tab_ea X h hm o.1 o.2
    have := X.thi k
    have p : InRegions (v.rd ++ v.wr) (v.ea m) (E.size k) := in_app (in_reg (h.k.2.1 ▸ X.rtab k (Nat.lt_of_le_of_lt (Nat.zero_le _) o.2)) e (by omega) i (by omega))
    have c := (mread (m := v.mem) e (E.size k)).trans (h.mr.tab k _ o.2)
    have l := le_lt (mm v.mem) (E.base k + E.size k * s.get q) (E.size k); rw [h.mr.tab k _ o.2] at l
    split at t <;> first | cases t; done | skip
    all_goals
      next w =>
      cases t; rw [w] at p c l
      refine one (by simp only [vexec, exec, readSrc32, State.load16, State.load32, p, ite_true]; rfl) (h.set ap hr ?_)
      simp only [Mem.readW, BitVec.toNat_setWidth]; rw [c]; omega
  | tput k b q x =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, m, hm, t⟩ := t
    obtain ⟨e, i⟩ := tab_ea X h hm o.1 o.2
    have := X.thi k
    have th := X.thi k
    have p : InRegions v.wr (v.ea m) (E.size k) := in_reg (h.k.2.1 ▸ X.rtab k (Nat.lt_of_le_of_lt (Nat.zero_le _) o.2)) e (by omega) i (by omega)
    have g := h.g _ _ hr
    have mr : Mr L E F _ (next E s (.tput k b q x)) := h.mr.tput X (n := s.get x) o.2
    have keep : (∀ n r, reg n = some r → (next E s (.tput k b q x)).get n = s.get n) ∧ (∀ y, (next E s (.tput k b q x)).getx y = s.getx y) ∧
        (next E s (.tput k b q x)).zf = s.zf ∧ (next E s (.tput k b q x)).cf = s.cf ∧ (next E s (.tput k b q x)).lt = s.lt := by cases k <;> exact mem_keeps
    generalize next E s (.tput k b q x) = s' at mr keep ⊢
    split at t <;> first | cases t; done | skip
    all_goals
      next w =>
      cases t; rw [w] at p mr e i th
      refine one (by simp only [vexec, exec, State.store16, State.store32, p, ite_true]; rfl) (h.wr X e (by omega) _ _ (ext_of (k := s.get x) ?_) keep mr)
      simp only [BitVec.toNat_setWidth, g]; omega
  | seen d z w q c =>
    cases c with
    | some => cases t
    | none =>
      simp only [trans] at t; split at t
      · next n =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨x, hx, y, hy, rfl⟩ := t
        obtain ⟨r, p, hr, hp, rfl⟩ := two_eq hx; obtain ⟨rd, rz, hd, hz, rfl⟩ := two_eq hy
        obtain ⟨v1, e1, cf, keep, r1⟩ := bts_link ap h hr hp
        have zr : rz ≠ r := fun z => n.2 (reg_inj hz (z ▸ hr))
        have gz : (v1.gpr rz).toNat = s.get z := by rw [keep _ zr]; exact h.g _ _ hz
        have r2 := r1.set ap hd gz
        rw [set_fl, set_comm s n.1] at r2
        have e : next E s (.seen d z w q none) = ((s.set d (ent (s.get w) (s.get q) (s.get d) (s.get z))).set w ((s.get w ||| bit (s.get q)) % 4294967296)).fl none none none := rfl
        have ev : eval .ae v1 = some !((s.get w).testBit (s.get q % 32)) := by simp [eval, cf]
        rw [e]; unfold ent
        cases b : (s.get w).testBit (s.get q % 32) <;> rw [b] at ev
        · exact ⟨_, by simp only [Cpu.execs, List.cons_append, List.nil_append, e1, Option.bind_some]; simp only [vexec, exec, execCmov, readSrc, Option.bind_some, ev, Option.map_some]; rfl, by
            simp only [Bool.false_eq_true, ite_false]; exact r2⟩
        · exact ⟨_, by simp only [Cpu.execs, List.cons_append, List.nil_append, e1, Option.bind_some]; simp only [vexec, exec, execCmov, readSrc, Option.bind_some, ev, Option.map_some]; rfl, by
            simp only [ite_true]; rw [set_self]; exact r1⟩
      · cases t
  | mark w q c =>
    cases c with
    | some => cases t
    | none =>
      obtain ⟨r, p, hr, hp, rfl⟩ := two_eq t
      obtain ⟨v1, e1, _, _, r1⟩ := bts_link ap h hr hp
      exact one e1 r1
  | qput b n x =>
    simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, m, hm, rfl⟩ := t
    obtain ⟨o1, o2, o3⟩ := o
    have := X.qhi
    simp only [memop, Option.bind_eq_some_iff] at hm; obtain ⟨b', hb, hm⟩ := hm; cases hm
    have e : (v.ea ⟨b', none, 1, n⟩).toNat = s.get b + n := by
      have := h.g _ _ hb; simp only [State.ea, BitVec.toNat_add, BitVec.toNat_ofInt, this]; omega
    have p : InRegions v.wr (v.ea ⟨b', none, 1, n⟩) 4 := in_reg (h.k.2.1 ▸ X.rseq (by omega)) e (by omega) (by omega) (by omega)
    have g := h.g _ _ hr
    refine one (by simp only [vexec, exec, State.store32, p, ite_true]; rfl) (h.wr X e (by omega) _ _ (ext_of (k := s.get x) ?_) mem_keeps ?_)
    · simp only [BitVec.toNat_setWidth, g]; omega
    · have := h.mr.qput X (i := (s.get b + n - E.q) / 4) (n := s.get x) (by omega)
      rwa [show E.q + 4 * ((s.get b + n - E.q) / 4) = s.get b + n by omega] at this
  | arg d a =>
    simp only [trans, Option.map_eq_some_iff] at t; obtain ⟨r, hr, rfl⟩ := t
    have := X.l.off a
    have e := sp_ea X h (k := L.p + L.off a) (by omega)
    rw [← Nat.add_assoc] at e
    have p : InRegions (v.rd ++ v.wr) (v.ea (spOp (L.p + L.off a))) 8 := in_appl (in_reg (h.k.1 ▸ X.rarg) e (by omega) (by omega) (by omega))
    refine one (by simp only [vexec, exec, readSrc, State.load64, p, ite_true]; rfl) (h.set ap hr ?_)
    have c := (mread (m := v.mem) e 8).trans (h.mr.arg a)
    have l := le_lt (mm v.mem) (F + L.p + L.off a) 8; rw [h.mr.arg a] at l
    simp only [Mem.readW, BitVec.toNat_setWidth]; rw [c]; omega
  | res r x =>
    simp only [trans] at t; split at t
    · next hn =>
      simp only [Option.map_eq_some_iff] at t; obtain ⟨q, hq, rfl⟩ := t
      have e := sp_ea X h (k := L.p + L.na + r.pos) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at e
      have p : InRegions v.wr (v.ea (spOp (L.p + L.na + r.pos))) 8 := in_reg (h.k.2.1 ▸ X.rres) e (by omega) (by omega) (by omega)
      have g := h.g _ _ hq
      refine one (by simp only [vexec, exec, State.store64, p, ite_true]; rfl) (h.wr X e (by omega) _ _ (ext_of (k := s.get x) (by simp only [BitVec.toNat_setWidth, g])) ?_
        (h.mr.res X hn (by rw [← g]; exact BitVec.isLt _)))
      cases r <;> exact mem_keeps
    · cases t

/-! ### Runs -/
/-- The machine's state for `v`. -/
def absOf (L : Layout A) (E : Env A) (v : State) : St :=
  absSt L E (v.gpr .rsp).toNat (fun n => match reg n with | some r => (v.gpr r).toNat | none => 0) (fun x j => (v.xmm (xmm x)).extractLsb' (8 * j) 8) (mm v.mem)
/-- What the machine's run gives of Verified Garbage's. `ok` and `called` say what a call does, if the function has any. -/
theorem run {Lab : Type} {code : Lab → List (Line (Op A) CC Lab)} (ap : Apart L) (all : ∀ l, (lines (trans L E.size E.feat) cc (code l)).isSome = true)
    (X : Fx L E (v.gpr .rsp).toNat v.rd v.wr) (arg : ∀ a, le (mm v.mem) ((v.gpr .rsp).toNat + L.p + L.off a) 8 = E.arg a) {ok : State → Prop} {called : State → State → Prop}
    (call : ∀ {u s}, Rel L E (v.gpr .rsp).toNat v u s → (machine E).callOk s → ok u ∧ ∀ t, called u t → ∃ s', (machine E).called s s' ∧ Rel L E (v.gpr .rsp).toNat v t s')
    {Q : St → Prop} {l} (r : Runs (machine E) code Q (code l) (absOf L E v)) :
    Runs { cpu with callOk := ok, called := called } (linesOf (trans L E.size E.feat) cc code)
      (fun t => ∃ u, Q u ∧ Mr L E (v.gpr .rsp).toNat (mm t.mem) u ∧ t.gpr .rsp = v.gpr .rsp ∧ t.gpr .rbp = v.gpr .rbp) (linesOf (trans L E.size E.feat) cc code l) v :=
  (link (R := Rel L E (v.gpr .rsp).toNat v) (fun h o t => by rw [Cpu.execs_with]; exact sim ap X h o t) (fun h => cond h) call all r
    ⟨fun n r h => by unfold absOf; rw [abs_get, ap n r h]; simp only [h], fun x _ _ => by cases x <;> rfl, noF, noF, noL, rfl, ⟨rfl, rfl, rfl⟩, abs_mr arg⟩
    (lines_at all l)).mono fun _ ⟨u, q, g⟩ => ⟨u, q, g.mr, BitVec.eq_of_toNat_eq g.sp, g.k.2.2⟩
/-- `decodeBlock`'s calls. -/
theorem Decode.calls (ap : Apart L) (X : Fx L E F v0.rd v0.wr) (cl : L.Calls) (g0 : L.g = 0) {u s} (h : Rel L E F v0 u s) (o : (machine E).callOk s) :
    (Decode.cpu L.S).callOk u ∧ ∀ t, (Decode.cpu L.S).called u t → ∃ s', (machine E).called s s' ∧ Rel L E F v0 t s' := by
  obtain ⟨a, b⟩ := h.mr.call X cl (v := Decode.call u) h.k.1 h.k.2.1 (by rw [g0]; exact h.sp) g0.symm o.2.1 o.2.2
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨s', m, mr, g, x, z, c, l⟩ := b _ ht (fun n => match reg n with | some r => (t.gpr r).toNat | none => 0) fun x j => (t.xmm (xmm x)).extractLsb' (8 * j) 8
  have sp : t.gpr .rsp = u.gpr .rsp := ht.sp
  exact ⟨s', m, fun n r hn => by rw [g n (ap n r hn)]; simp only [hn], fun d j _ => by rw [x], fun b e => (by rw [z] at e; cases e), fun b e => (by rw [c] at e; cases e),
    fun b e => (by rw [l] at e; cases e), by rw [sp]; exact h.sp, ⟨ht.rd.trans h.k.1, ht.wr.trans h.k.2.1, (List.cons.inj ht.kept).1.trans h.k.2.2⟩, mr⟩
end Lz4.AMD64
