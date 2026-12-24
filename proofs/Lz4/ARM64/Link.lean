import Lz4.ARM64.Vg
/-! Each step of the machine is some of arm64's instructions, so what is proved of the first holds of the second. -/
namespace Lz4.ARM64
open VG VG.AArch64
open Lz4.Fast (slt low low_spec low_set xor64 bit upd)
variable {A : Type} {R : N → Option Reg} {L : Layout A} {E : Env A} {F : Nat} {v0 v : State} {s : St}

/-- What a choice of registers has to be. Nothing is both in a register and in the frame. -/
structure Regs (R : N → Option Reg) (L : Layout A) : Prop where
  inj : ∀ a b r, R a = some r → R b = some r → a = b
  no : ∀ a r, R a = some r → r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29
  slots : ∀ n r, R n = some r → L.slot n = none
theorem vreg_inj {a b : V} : vreg a = vreg b ↔ a = b := by cases a <;> cases b <;> simp [vreg]

/-! ### Registers and flags -/
theorem Rel.set (ro : Regs R L) (h : Rel R L E F v0 v s) {d r} (hd : R d = some r) {sz : Size} {w : BitVec sz.bits} {n : Nat} (e : w.toNat = n) :
    Rel R L E F v0 (v.write sz r w) (s.set d n) := by
  obtain ⟨_, _, _, _, c0, c1, c2, c3⟩ := set_keeps s d n
  have ⟨_, _, n1, n2⟩ := ro.no d r hd
  refine ⟨fun n' r' h' => ?_, fun x j hj => by rw [c0]; exact h.x x j hj, c1 ▸ h.zf, c2 ▸ h.cf, c3 ▸ h.lt, h.sp, ?_, h.mr.same (same_set (ro.slots d r hd) n)⟩
  · rw [St.get_set]; simp only [State.write]; split
    · next q =>
      subst q; rw [ite_eq_left (ro.inj _ _ _ h' hd)]; have := w.isLt
      rw [BitVec.toNat_setWidth, e, Nat.mod_eq_of_lt]
      cases sz <;> simp only [Size.bits] at this <;> omega
    · next q => rw [ite_eq_right (fun z => q (by subst z; rw [hd] at h'; exact (Option.some.inj h').symm))]; exact h.g n' r' h'
  · simp only [State.write, n1.symm, n2.symm, ite_false]; exact h.k
/-- A scratch register. -/
theorem Rel.scr (ro : Regs R L) (h : Rel R L E F v0 v s) {r} (hr : r = .x15 ∨ r = .x16) {sz : Size} {w : BitVec sz.bits} : Rel R L E F v0 (v.write sz r w) s :=
  ⟨fun n' r' h' => by
    have := ro.no n' r' h'
    simp only [State.write]; rw [ite_eq_right (fun e => by subst e; exact hr.elim this.1 this.2.1)]; exact h.g n' r' h',
   h.x, h.zf, h.cf, h.lt, h.sp, by rcases hr with rfl | rfl <;> exact h.k, h.mr⟩
theorem Rel.fl (h : Rel R L E F v0 v s) {z c l : Option Bool} {n z' c' o : Bool} (hz : ∀ b, z = some b → z' = b) (hc : ∀ b, c = some b → c' = !b)
    (hl : ∀ b, l = some b → (n != o) = b) : Rel R L E F v0 { v with c := c', nf := n, zf := z', vf := o } (s.fl z c l) :=
  ⟨fun n r q => (h.g n r q).trans (get_fl ..).symm, fun x j hj => Eq.trans (by cases x <;> rfl) (h.x x j hj), hz, hc, hl, h.sp, h.k, h.mr.same (same_fl z c l)⟩
theorem no {p : Bool → Prop} : ∀ b, (none : Option Bool) = some b → p b := fun _ h => by cases h
theorem so {a b : Bool} (h : b = a) : ∀ c, some a = some c → b = c := fun _ e => h.trans (Option.some.inj e)
/-- The flags as they were are no less than undefined. -/
theorem Rel.un (h : Rel R L E F v0 v s) : Rel R L E F v0 v (s.fl none none none) := h.fl (v := v) (c' := v.c) (n := v.nf) (z' := v.zf) (o := v.vf) no no no
theorem Rel.setx (h : Rel R L E F v0 v s) (d : V) {w : BitVec 128} {f : Nat → VG.Byte} (hd : ∀ j, j < 16 → f j = w.extractLsb' (8 * j) 8) :
    Rel R L E F v0 (v.setV (vreg d) w) (s.setx d f) := by
  obtain ⟨c0, c1, c2, c3⟩ := setx_keeps s d f
  refine ⟨fun n r q => by rw [c0]; exact h.g n r q, fun x j hj => ?_, c1 ▸ h.zf, c2 ▸ h.cf, c3 ▸ h.lt, h.sp, h.k, h.mr.same (same_setx d f)⟩
  rw [St.getx_setx]; simp only [State.setV, vreg_inj]; split
  · exact hd j hj
  · exact h.x x j hj
/-- Memory is all that changes, apart from what is in the frame. -/
theorem Rel.wr (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {a : Addr} {n w : Nat} (e : a.toNat = n) (hw : n + w ≤ 18446744073709551616)
    (u : BitVec (8 * w)) (f : Nat → VG.Byte) (hf : ∀ j, j < w → f j = u.extractLsb' (8 * j) 8) {s' : St}
    (q : (∀ n r, R n = some r → s'.get n = s.get n) ∧ (∀ x, s'.getx x = s.getx x) ∧ s'.zf = s.zf ∧ s'.cf = s.cf ∧ s'.lt = s.lt)
    (r : Mr L E F (put (mm v.mem) n w f) s') : Rel R L E F v0 { v with mem := v.mem.write a w u } s' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := q
  exact ⟨fun n r q => (h.g n r q).trans (e1 n r q).symm, fun x j hj => by rw [e2]; exact h.x x j hj, e3 ▸ h.zf, e4 ▸ h.cf, e5 ▸ h.lt, h.sp, h.k,
    r.congr X fun _ ha => mwrite e hw u f hf ha⟩
theorem mem_keeps {m t u q} {o0 o1 o2} : (∀ n r, R n = some r → ({ s with m := m, t := t, u := u, q := q, o0 := o0, o1 := o1, o2 := o2 } : St).get n = s.get n) ∧
    (∀ x, ({ s with m := m, t := t, u := u, q := q, o0 := o0, o1 := o1, o2 := o2 } : St).getx x = s.getx x) ∧ s.zf = s.zf ∧ s.cf = s.cf ∧ s.lt = s.lt :=
  ⟨fun n _ _ => by cases n <;> rfl, fun x => by cases x <;> rfl, rfl, rfl, rfl⟩

theorem gx (h : Rel R L E F v0 v s) {n r} (q : R n = some r) : (v.read .x r).toNat = s.get n := by
  simp only [State.read, Size.bits, BitVec.setWidth_eq]; exact h.g n r q
theorem gw (h : Rel R L E F v0 v s) {n r} (q : R n = some r) : (v.read .w r).toNat = s.get n % 4294967296 := by
  simp only [State.read, Size.bits, BitVec.toNat_setWidth, h.g n r q]
theorem write_write {a b : BitVec 64} {d : Reg} : (v.write .x d a).write .x d b = v.write .x d b := by
  simp only [State.write]; congr 1; funext r; split <;> rfl
theorem read_write {a : BitVec 64} {d : Reg} : (v.write .x d a).read .x d = a := by
  simp only [State.write, State.read, ite_true, Size.bits, BitVec.setWidth_eq]
theorem write_w {k : Nat} (hk : k ≤ 32) {x : BitVec k} {d : Reg} : v.write .w d (x.setWidth 32) = v.write .x d (x.setWidth 64) := by
  have : (x.setWidth 32).setWidth 64 = (x.setWidth 64).setWidth 64 := by
    have := x.isLt; have := Nat.pow_le_pow_right (n := 2) (by decide) hk
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  simp only [State.write, Size.bits, this]
theorem set_self (s : St) (d : N) : s.set d (s.get d) = s := by cases d <;> rfl
theorem set_fl (s : St) (d : N) (n : Nat) (a b c) : (s.fl a b c).set d n = (s.set d n).fl a b c := by cases d <;> rfl

/-! ### Flags of a comparison -/
theorem dec_zero (r : BitVec 64) : decide (r = 0) = decide (r.toNat = 0) := by
  congr 1; exact propext ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

/-- The flags of `a - b`. -/
theorem sub_fl {a b : BitVec 64} : decide (a + ~~~b + 1#64 = 0) = decide (a.toNat = b.toNat) ∧
    decide (2 ^ 64 ≤ a.toNat + (~~~b).toNat + 1) = !decide (a.toNat < b.toNat) ∧ a + ~~~b + 1#64 = a - b := by
  have e : a + ~~~b + 1#64 = a - b := by rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  have h1 := a.isLt; have h2 := b.isLt
  refine ⟨?_, ?_, e⟩
  · rw [e, dec_zero, BitVec.toNat_sub]; congr 1; apply propext; omega
  · rw [BitVec.toNat_not, ← decide_not]; congr 1; apply propext; omega

theorem sub_toNat {a b : BitVec 64} : (a - b).toNat = (((a.toNat : Int) - b.toNat) % W64).toNat := by
  rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega

theorem some_not {a b : Bool} (h : b = !a) : ∀ c, some a = some c → b = !c := fun _ e => h.trans (by rw [Option.some.inj e])
/-- N ≠ V after a comparison is "less than, signed". -/
theorem less_flags (a b : BitVec 64) :
    ((a + ~~~b + BitVec.ofNat 64 true.toNat).msb != decide ((a + ~~~b + BitVec.ofNat 64 true.toNat).toInt ≠ a.toInt + (~~~b).toInt + (true.toNat : Nat))) = less a.toNat b.toNat := by
  have h1 := a.isLt; have h2 := b.isLt
  have e : (a + ~~~b + BitVec.ofNat 64 true.toNat).toNat = (a.toNat + (18446744073709551615 - b.toNat) + 1) % 18446744073709551616 := by
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, Bool.toNat_true]; omega
  have e2 : (~~~b).toNat = 18446744073709551615 - b.toNat := by simp only [BitVec.toNat_not]
  generalize a + ~~~b + BitVec.ofNat 64 true.toNat = r at *
  generalize ~~~b = nb at *
  unfold less; rw [less'.2]; unfold slt
  rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e2, e]
  simp only [Bool.toNat_true]
  generalize a.toNat = x at *; generalize b.toNat = y at *
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
  split <;> split <;> split <;> omega
theorem cmp_link (h : Rel R L E F v0 v s) {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    Rel R L E F v0 (v.flagsAdd a (~~~b) true) (cmpfl s x y) := by
  subst ha hb; exact h.fl (so sub_fl.1) (some_not sub_fl.2.1) (so (less_flags a b))
theorem subs_link (ro : Regs R L) (h : Rel R L E F v0 v s) {d r} (hd : R d = some r) {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    Rel R L E F v0 (v.addWithCarry .x r a (~~~b) true) (cmpfl (s.set d (subv x y)) x y) := by
  subst ha hb
  exact (h.set ro hd (sz := .x) ((congrArg BitVec.toNat sub_fl.2.2).trans sub_toNat)).fl (so sub_fl.1) (some_not sub_fl.2.1) (so (less_flags a b))
theorem cmpw_link (h : Rel R L E F v0 v s) {a b : BitVec 32} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) :
    Rel R L E F v0 (v.flagsAdd a (~~~b) true) (zfl s (x = y)) := by
  refine h.fl (so ?_) no no
  subst ha hb
  congr 1; apply propext; rw [← BitVec.toNat_inj]; have := a.isLt; have := b.isLt
  rw [show (0 : BitVec 32).toNat = 0 from rfl]
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, Bool.toNat_true]; omega

theorem cond (h : Rel R L E F v0 v s) {k : CC} {b} (e : holds s k = some b) : cpu.cond (cc k) v = some b := by
  have hz := h.zf; have hc := h.cf; have hl := h.lt
  refine congrArg some ?_
  cases k <;> simp only [holds, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
  case e => exact hz _ e
  case ne => obtain ⟨z, e, rfl⟩ := e; simp [cc, CondCode.holds, hz _ e]
  case b => simp [cc, CondCode.holds, hc _ e]
  case ae => obtain ⟨z, e, rfl⟩ := e; simp [cc, CondCode.holds, hc _ e]
  case a | be => obtain ⟨c, e, z, e', rfl⟩ := e; simp [cc, CondCode.holds, hc _ e, hz _ e']
  case l => exact hl _ e
  case ge => obtain ⟨c, e, rfl⟩ := e; have := hl _ e; simp only [cc, CondCode.holds]; subst this; cases v.nf <;> cases v.vf <;> rfl
  case g | le => obtain ⟨c, e, z, e', rfl⟩ := e; have := hl _ e; simp only [cc, CondCode.holds, hz _ e']; subst this; cases v.nf <;> cases v.vf <;> cases z <;> rfl

/-! ### Immediates and bits -/
theorem bitmask_eq {n i j} (t : bitmask n i = some j) : ∃ a b c, j = [i a b c] ∧ decodeBitMaskValid a b c = true ∧ (decodeBitMask a b c).toNat = n := by
  simp only [bitmask, Option.map_eq_some_iff] at t; obtain ⟨⟨a, b, c⟩, e, rfl⟩ := t
  have all : ∀ x ∈ bitmasks, decodeBitMaskValid x.2.1 x.2.2.1 x.2.2.2 = true ∧ (decodeBitMask x.2.1 x.2.2.1 x.2.2.2).toNat = x.1 := by decide +kernel
  obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 e
  exact ⟨a, b, c, rfl, all (n, a, b, c) (by rw [e]; simp)⟩
theorem movI_eq {d n j} (t : movI d n = some j) : ∃ u : BitVec 64, cpu.execs j v = some (v.write .x d u) ∧ u.toNat = n := by
  unfold movI at t
  split at t
  · next e => cases t; subst e; exact ⟨0, rfl, rfl⟩
  split at t
  · next e => cases t; subst e; exact ⟨_, by simp only [Cpu.execs, exec, Size.bits, Nat.reduceMul, Nat.reduceLT, ite_true, Option.bind_some]; rfl, by decide⟩
  split at t
  · next e =>
    cases t; subst e
    exact ⟨_, by simp only [Cpu.execs, exec, Size.bits, Option.bind_some, read_write, write_write, Nat.reduceMul, Nat.reduceLT, ite_true]; rfl, by decide⟩
  split at t
  · next e =>
    cases t; subst e
    exact ⟨_, by simp only [Cpu.execs, exec, Size.bits, Option.bind_some, read_write, write_write, Nat.reduceMul, Nat.reduceLT, ite_true]; rfl, by decide⟩
  · obtain ⟨a, b, c, rfl, q1, q2⟩ := bitmask_eq t
    exact ⟨_, by simp only [Cpu.execs, exec, q1, ite_true, Option.bind_some], q2⟩
theorem imm_eq {n i j k} (t : imm n i j = some k) : (n < 4096 ∧ k = [i n]) ∨ ∃ m, m < 4096 ∧ m * 4096 = n ∧ k = [j m] := by
  unfold imm at t; split at t
  · next h => cases t; exact .inl ⟨h, rfl⟩
  · split at t
    · next h => cases t; exact .inr ⟨_, h.2, by omega, rfl⟩
    · cases t
theorem of_lt {n : Nat} (hn : n < 16777216) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
/-- `ROR` by `32 - n` is `ROL` by `n`. -/
theorem ror_eq {x : BitVec 32} {n : Nat} (h1 : 2 ≤ n) (h2 : n < 32) : (x.rotateRight (32 - n)).toNat = rol32 x.toNat n := by
  have e : x.rotateRight (32 - n) = x.rotateLeft n := by
    rw [BitVec.rotateRight_def, BitVec.rotateLeft_def, Nat.mod_eq_of_lt (show 32 - n < 32 by omega), Nat.mod_eq_of_lt (show n < 32 by omega),
      show 32 - (32 - n) = n by omega, BitVec.or_comm]
  rw [e, rol_eq h1 (by omega)]
/-- `RBIT` then `CLZ` finds the lowest bit set. -/
theorem rbit_clz {x : BitVec 64} (h : x.toNat ≠ 0) : x.reverse.clz.toNat = low x.toNat := by rw [← BitVec.ctz_eq_reverse_clz]; exact ctz_low h

/-! ### Accesses -/
theorem execs_append {j k : List Instr} : ∀ {v}, cpu.execs (j ++ k) v = (cpu.execs j v).bind (cpu.execs k) := by
  induction j with
  | nil => intro v; rfl
  | cons i j ih => intro v; simp only [List.cons_append, Cpu.execs, Option.bind_assoc]; congr 1; funext w; exact ih
theorem one {j : Instr} {v' : State} {s' : St} (e : exec j v = some v') (r : Rel R L E F v0 v' s') : ∃ v', cpu.execs [j] v = some v' ∧ Rel R L E F v0 v' s' :=
  ⟨v', by simp only [Cpu.execs, e, Option.bind_some], r⟩
theorem ld_ok {a : Addr} {w : Nat} (p : InRegions (v.rd ++ v.wr) a w) : v.load a w = some (v.mem.read a w) := by simp only [State.load, p, ite_true]
theorem st_ok {a : Addr} {w : Nat} {u} (p : InRegions v.wr a w) : v.store a w u = some { v with mem := v.mem.write a w u } := by simp only [State.store, p, ite_true]
theorem ldS (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {a : Addr} {n w : Nat} (e : a.toNat = n) (o : E.rd n w) :
    v.load a w = some (v.mem.read a w) ∧ (v.mem.read a w).toNat = le s.m n w := by
  obtain ⟨b, p, q⟩ := X.load n w o
  exact ⟨ld_ok (by rw [h.k.1, h.k.2.1]; exact p a e), (mread e w).trans (le_congr fun j hj => h.mr.o _ (by omega) (q j hj))⟩
theorem stD (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {n w : Nat} (o : E.wr n w) :
    (∀ a : Addr, a.toNat = n → InRegions v.wr a w) ∧ n + w ≤ 18446744073709551616 := by
  obtain ⟨b, p, _⟩ := X.store n w o
  exact ⟨by rw [h.k.2.1]; exact p, by omega⟩

theorem sx9 {d : Int} (h1 : -256 ≤ d) (h2 : d < 256) : ((BitVec.ofInt 9 d).signExtend 64).toNat = (d % 18446744073709551616).toNat := by
  have : (BitVec.ofInt 9 d).toInt = d := by rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold BitVec.signExtend; rw [this, BitVec.toNat_ofInt]; rfl
theorem offs_eq {w d i j x b} {a : Addr} (e : offs w d i j = some x) (hw : w ≤ 16) (ha : a.toNat = (((v.gpr b).toNat + d) % W64).toNat) :
    (∃ k, x = i k ∧ addr v w b k = some a) ∨ ∃ o, x = j o ∧ v.gpr b + o.signExtend 64 = a := by
  unfold offs at e; split at e
  · next c =>
    cases e; refine .inl ⟨_, rfl, ?_⟩
    obtain ⟨c0, c1, c2⟩ := c
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le c0
    simp only [addr, Int.toNat_natCast]; rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1
    apply BitVec.eq_of_toNat_eq; rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · split at e
    · next c =>
      cases e; refine .inr ⟨_, rfl, ?_⟩
      apply BitVec.eq_of_toNat_eq; rw [ha, BitVec.toNat_add, sx9 c.1 c.2]; omega
    · cases e
/-- The instruction that does the access, after one that adds up its address if it needs that. `P v a x`: in `v`, `x` is the access at `a`. -/
theorem at_eq (ro : Regs R L) (h : Rel R L E F v0 v s) {a i j k} (t : at_ R a i j = some k) {P : State → Addr → Instr → Prop}
    (hi : ∀ {v : State} {b d x}, i b d = some x → ∀ a : Addr, a.toNat = (((v.gpr b).toNat + d) % W64).toNat → P v a x)
    (hj : ∀ {v : State} {b c x}, j b c = some x → P v (v.gpr b + v.gpr c) x) :
    ∃ pre x v' a', k = pre ++ [x] ∧ cpu.execs pre v = some v' ∧ Rel R L E F v0 v' s ∧ (∀ r, r ≠ .x15 → v'.gpr r = v.gpr r) ∧ a'.toNat = s.ea a ∧ P v' a' x := by
  obtain ⟨b, x, d⟩ := a
  simp only [at_, Option.bind_eq_some_iff] at t; obtain ⟨b', hb, t⟩ := t
  have gb := h.g _ _ hb
  have lt : s.ea ⟨b, x, d⟩ < 2 ^ 64 := by simp only [St.ea]; omega
  have ae : (BitVec.ofNat 64 (s.ea ⟨b, x, d⟩)).toNat = s.ea ⟨b, x, d⟩ := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  cases x with
  | none =>
    simp only [Option.map_eq_some_iff] at t; obtain ⟨y, hy, rfl⟩ := t
    exact ⟨[], y, v, _, rfl, rfl, h, fun _ _ => rfl, ae, hi hy _ (by rw [ae, gb]; simp only [St.ea, St.idx]; omega)⟩
  | some x =>
    simp only [Option.bind_eq_some_iff] at t; obtain ⟨x', hx, t⟩ := t
    have gx' := h.g _ _ hx
    split at t
    · next y hy hd =>
      cases t
      have hd : d = 0 := of_decide_eq_true hd
      exact ⟨[], y, v, _, rfl, rfl, h, fun _ _ => rfl, by subst hd; simp only [St.ea, St.idx, BitVec.toNat_add, gb, gx']; omega, hj hy⟩
    · simp only [Option.map_eq_some_iff] at t; obtain ⟨y, hy, rfl⟩ := t
      refine ⟨[_], y, _, _, rfl, rfl, h.scr ro (.inl rfl), fun r hr => by simp only [State.write, hr, ite_false], ae, hi hy _ ?_⟩
      rw [ae]; simp only [State.write, State.read, ite_true, Size.bits, BitVec.setWidth_eq, BitVec.toNat_add, gb, gx', St.ea, St.idx]; omega

theorem msize_eq {w z} (e : msize w = some z) : w = z.bytes := by unfold msize at e; split at e <;> cases e <;> rfl
/-- A load. The rest of what it did is in `v'`. -/
theorem ld_link (X : Fx L E F v0.rd v0.wr) (ro : Regs R L) (h : Rel R L E F v0 v s) {w t a k} (o : E.rd (s.ea a) w) (e : ld R w t a = some k) :
    ∃ v' u, cpu.execs k v = some (v'.write .x t u) ∧ Rel R L E F v0 v' s ∧ u.toNat = le s.m (s.ea a) w ∧ ∀ r, r ≠ .x15 → v'.gpr r = v.gpr r := by
  simp only [ld, Option.bind_eq_some_iff] at e; obtain ⟨z, hz, e⟩ := e
  have := msize_eq hz; subst this
  obtain ⟨pre, x, v', a', rfl, e1, r, kp, ha, p⟩ := at_eq ro h e (P := fun v a x => exec x v = (v.load a z.bytes).map fun u => v.write .x t (u.setWidth 64))
    (fun {v b d x} e a ha => by
      rcases offs_eq (v := v) e (by cases z <;> decide) ha with ⟨k, rfl, q⟩ | ⟨o, rfl, q⟩
      · cases z <;> simp only [ldI, exec, MemSize.bytes, Size.bytes] at q ⊢ <;> rw [q] <;> simp only [Option.bind_some, Size.bits, write_w (Nat.le_refl _), write_w (show 8 * 1 ≤ 32 by decide), write_w (show 8 * 2 ≤ 32 by decide)]
      · simp only [exec]; rw [q])
    (fun {v b c x} e => by cases e; simp only [exec, addrR, Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero])
  obtain ⟨q1, q2⟩ := ldS X r ha o
  refine ⟨v', (v'.mem.read a' z.bytes).setWidth 64, ?_, r, ?_, kp⟩
  · rw [execs_append, e1, Option.bind_some]; simp only [Cpu.execs, p, q1, Option.map_some, Option.bind_some]
  · have := le_lt s.m (s.ea a) z.bytes; rw [BitVec.toNat_setWidth, q2, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (by cases z <;> decide))]
/-- A store. -/
theorem st_link (ro : Regs R L) (h : Rel R L E F v0 v s) {w t a k} (e : st R w t a = some k) (nt : t ≠ .x15) (p : ∀ a' : Addr, a'.toNat = s.ea a → InRegions v.wr a' w) :
    ∃ v' a', cpu.execs k v = some { v' with mem := v'.mem.write a' w ((v.gpr t).setWidth (8 * w)) } ∧ Rel R L E F v0 v' s ∧ a'.toNat = s.ea a := by
  simp only [st, Option.bind_eq_some_iff] at e; obtain ⟨z, hz, e⟩ := e
  have := msize_eq hz; subst this
  obtain ⟨pre, x, v', a', rfl, e1, r, kp, ha, q⟩ := at_eq ro h e (P := fun v a x => exec x v = v.store a z.bytes ((v.gpr t).setWidth (8 * z.bytes)))
    (fun {v b d x} e a ha => by
      rcases offs_eq (v := v) e (by cases z <;> decide) ha with ⟨k, rfl, q⟩ | ⟨o, rfl, q⟩
      · cases z <;> simp only [stI, exec, MemSize.bytes, Size.bytes] at q ⊢ <;> rw [q] <;> simp only [Option.bind_some, State.read, Size.bits] <;> congr 1 <;>
          first | rfl | exact BitVec.setWidth_setWidth_of_le _ (by decide)
      · simp only [exec]; rw [q]; simp only [State.read, Size.bits, BitVec.setWidth_eq])
    (fun {v b c x} e => by cases e; simp only [exec, addrR, Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero, State.read, Size.bits, BitVec.setWidth_eq])
  refine ⟨v', a', ?_, r, ha⟩
  rw [execs_append, e1, Option.bind_some]
  simp only [Cpu.execs, q, st_ok (show InRegions v'.wr a' z.bytes by rw [r.k.2.1, ← h.k.2.1]; exact p a' ha), Option.bind_some, kp t nt]

theorem two_eq {d a i j} (t : two R d a i = some j) : ∃ r q, R d = some r ∧ R a = some q ∧ j = i r q := by
  simp only [two, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, q, hq, rfl⟩ := t; exact ⟨r, q, hr, hq, rfl⟩
theorem three_eq {d a b i j} (t : three R d a b i = some j) : ∃ r q p, R d = some r ∧ R a = some q ∧ R b = some p ∧ j = i r q p := by
  simp only [three, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, t⟩ := t; obtain ⟨q, p, hq, hp, rfl⟩ := two_eq t; exact ⟨r, q, p, hr, hq, hp, rfl⟩
theorem bits_eq {d a n i j} (t : bits R d a n i = some j) : ∃ r q x y z, R d = some r ∧ R a = some q ∧ j = [i r q x y z] ∧ decodeBitMaskValid x y z = true ∧ (decodeBitMask x y z).toNat = n := by
  simp only [bits, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, q, hq, t⟩ := t; obtain ⟨x, y, z, rfl, e⟩ := bitmask_eq t; exact ⟨r, q, x, y, z, hr, hq, rfl, e⟩
/-- One of three instructions, each of which does the same to the second source `w`. -/
theorem bin_eq (h : Rel R L E F v0 v s) {d a x r i j k} (t : bin R d a x r i j = some k) {P : Reg → Reg → BitVec 64 → Instr → Prop}
    (h1 : ∀ d a b, P d a (v.read .x b) (r d a b)) (h2 : ∀ d a n, n < 4096 → P d a (BitVec.ofNat 64 n) (i d a n))
    (h3 : ∀ d a n, n < 4096 → P d a (BitVec.ofNat 64 (n * 4096)) (j d a n)) :
    ∃ r q w y, R d = some r ∧ R a = some q ∧ w.toNat = s.src x ∧ k = [y] ∧ P r q w y := by
  cases x with
  | r b => obtain ⟨r, q, p, hr, hq, hp, rfl⟩ := three_eq t; exact ⟨r, q, _, _, hr, hq, gx h hp, rfl, h1 ..⟩
  | i n =>
    simp only [bin, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, q, hq, t⟩ := t
    rcases imm_eq t with ⟨hn, rfl⟩ | ⟨m, hm, e, rfl⟩
    · exact ⟨r, q, _, _, hr, hq, show _ = n from of_lt (by omega), rfl, h2 _ _ _ hn⟩
    · exact ⟨r, q, _, _, hr, hq, show _ = n from (of_lt (by omega)).trans e, rfl, h3 _ _ _ hm⟩

/-! ### Values -/
section
variable {a b : BitVec 64} {x y n : Nat}
theorem add_eq (ha : a.toNat = x) (hb : b.toNat = y) : (a + b).toNat = (x + y) % W64 := by subst ha hb; exact BitVec.toNat_add ..
theorem sub_eq (ha : a.toNat = x) (hb : b.toNat = y) : (a - b).toNat = subv x y := by subst ha hb; exact sub_toNat
theorem and_eq (ha : a.toNat = x) (hb : b.toNat = y) : (a &&& b).toNat = x &&& y := by subst ha hb; exact BitVec.toNat_and ..
theorem or_eq (ha : a.toNat = x) (hb : b.toNat = y) : (a ||| b).toNat = x ||| y := by subst ha hb; exact BitVec.toNat_or ..
theorem mul_eq (ha : a.toNat = x) (hb : b.toNat = y) : (a * b).toNat = mul64 x y := by subst ha hb; rw [BitVec.toNat_mul, mul64]
theorem shl_eq (ha : a.toNat = x) (hn : n < 64) : (a <<< n).toNat = shl64 x n := by
  subst ha; rw [BitVec.toNat_shiftLeft, shl64, Nat.mod_eq_of_lt hn]
theorem shr_eq (ha : a.toNat = x) : (a >>> n).toNat = x / 2 ^ n := by subst ha; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem xor_eq (ha : a.toNat = x) (hb : b.toNat = y) : (a ^^^ b).toNat = xor64 x y := by subst ha hb; rw [BitVec.toNat_xor, xor64]
end
section
variable {a b : BitVec 32} {x y n : Nat}
theorem mulw_eq (ha : a.toNat = x % 4294967296) (hb : b.toNat = y % 4294967296) : (a * b).toNat = mul32 x y := by
  rw [BitVec.toNat_mul, ha, hb]; exact (mulw'.2 _ _).symm
theorem shrw_eq (ha : a.toNat = x % 4294967296) : (a >>> n).toNat = shr32 x n := by
  rw [BitVec.toNat_ushiftRight, ha, Nat.shiftRight_eq_div_pow]; exact (shrw'.2 _ _).symm
theorem rolw_eq (ha : a.toNat = x % 4294967296) (h1 : 2 ≤ n) (h2 : n < 32) : (a.rotateRight (32 - n)).toNat = rol32 x n := by
  rw [ror_eq h1 h2, ha, show rol32 x n = _ from rolw'.2 _ _, show rol32 (x % 4294967296) n = _ from rolw'.2 _ _, Nat.mod_mod]
theorem bit_eq (ha : a.toNat = 1) (hb : b.toNat = y % 4294967296) : (a <<< (b.toNat % 32)).toNat = bit y := by
  have : 2 ^ (y % 32) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))
  rw [BitVec.toNat_shiftLeft, ha, hb, show y % 4294967296 % 32 = y % 32 by omega, Nat.shiftLeft_eq, Nat.one_mul, bit]; exact Nat.mod_eq_of_lt this
theorem orw_eq (ha : a.toNat = x % 4294967296) (hb : b.toNat = bit y) : (a ||| b).toNat = (x ||| bit y) % 4294967296 := by
  have l : bit y < 2 ^ 32 := hb ▸ b.isLt
  rw [BitVec.toNat_or, ha, hb, show 4294967296 = 2 ^ 32 from rfl, Nat.or_mod_two_pow, Nat.mod_eq_of_lt l]
theorem tst_bit (ha : a.toNat = bit y) (hb : b.toNat = x % 4294967296) : decide (a &&& b = 0) = !x.testBit (y % 32) := by
  have l : bit y < 2 ^ 32 := ha ▸ a.isLt
  have e : (a &&& b).toNat = x &&& bit y := by
    rw [BitVec.toNat_and, ha, hb, Nat.and_comm, show 4294967296 = 2 ^ 32 from rfl]
    conv => lhs; rw [← Nat.mod_eq_of_lt l]
    rw [← Nat.and_mod_two_pow]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right l)
  have q : decide (a &&& b = 0) = decide ((a &&& b).toNat = 0) := by congr 1; exact propext ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [q, e, ← Lz4.Fast.and_bit]; cases h : (x &&& bit y != 0) <;> simp_all
end
/-- Fewer flags. -/
theorem Rel.z {z c l} (h : Rel R L E F v0 v (s.fl z c l)) : Rel R L E F v0 v (s.fl z none none) :=
  h.fl (v := v) (c' := v.c) (n := v.nf) (z' := v.zf) (o := v.vf) h.zf no no

/-! ### Accesses to the frame, the tables and the vectors -/
theorem sp_ea (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {k n : Nat} (e : F + k = n + L.g) (hn : n ≤ F + L.p + L.na + L.nr) :
    (v.sp + BitVec.ofNat 64 k).toNat = n := by
  have := h.sp; have := X.top
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem spAt_eq {k i j} (t : spAt k i = some j) : (k % 8 = 0 ∧ k < 32768) ∧ j = [i k] := by
  unfold spAt at t; split at t
  · next h => cases t; exact ⟨h, rfl⟩
  · cases t
theorem slot_in (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {d k} (hk : L.slot d = some k) :
    (v.sp + BitVec.ofNat 64 (L.g + k)).toNat = F + k ∧ F + k + 8 ≤ 18446744073709551616 ∧ InRegions v.wr (v.sp + BitVec.ofNat 64 (L.g + k)) 8 := by
  have := X.l.slot _ _ hk; have := X.l.pq; have := X.top
  have e := sp_ea X h (k := L.g + k) (n := F + k) (by omega) (by omega)
  exact ⟨e, by omega, in_reg (h.k.2.1 ▸ X.rfr (by omega)) e (by omega) (by omega) (by omega)⟩
/-- A store in the frame, and a load. -/
theorem slot_put (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {d k r n j} (hd : R d = none) (hk : L.slot d = some k) (g : (v.gpr r).toNat = n)
    (t : spAt (L.g + k) (.strSp r) = some j) : ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (s.set d n) := by
  obtain ⟨c, rfl⟩ := spAt_eq t
  obtain ⟨e, l, p⟩ := slot_in X h hk
  obtain ⟨_, _, _, _, c0, c1, c2, c3⟩ := set_keeps s d n
  refine one (by simp only [exec, c, and_self, ite_true, st_ok p]; rfl) (h.wr X e l _ _ (ext_of (k := n) (by rw [BitVec.toNat_setWidth, show (v.read .x r).toNat = n by simp only [State.read, Size.bits, BitVec.setWidth_eq]; exact g]))
    ⟨fun n q hq => ?_, c0, c1, c2, c3⟩ (h.mr.slot X hk (by rw [← g]; exact BitVec.isLt _)))
  rw [St.get_set, ite_eq_right (fun z => by subst z; rw [hd] at hq; cases hq)]
theorem slot_get (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {d a k r j} (hd : R d = some r) (hk : L.slot a = some k)
    (t : spAt (L.g + k) (.ldrSp r) = some j) : ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (s.set d (s.get a)) := by
  obtain ⟨c, rfl⟩ := spAt_eq t
  obtain ⟨e, l, p⟩ := slot_in X h hk
  refine one (by simp only [exec, c, and_self, ite_true, ld_ok (in_app p), Option.map_some]; rfl) (h.set ro hd (sz := .x) ?_)
  rw [BitVec.setWidth_eq]; exact (mread (m := v.mem) e 8).trans (h.mr.sl _ _ hk)
theorem tab_ea (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {k : Tb} {b q : N} {b' q' z} (hz : msize (E.size k) = some z) (hb : R b = some b') (hq : R q = some q')
    (o1 : s.get b = E.base k) (o2 : s.get q < E.len k) :
    (addrR v z b' q' true).toNat = E.base k + E.size k * s.get q ∧ E.base k + E.size k * s.get q + E.size k ≤ E.base k + E.size k * E.len k := by
  have hb := h.g _ _ hb; have hq := h.g _ _ hq; have c := X.cell o2; have := X.thi k
  refine ⟨?_, by omega⟩
  simp only [addrR, ite_true]
  rcases X.size k with w | w <;> rw [w] at hz c this ⊢ <;> cases hz <;>
    simp only [MemSize.log, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hb, hq, o1] <;> omega
theorem ldx_link (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) (d : V) {a : Addr} {n : Nat} (e : a.toNat = n) (o : E.rd n 16) :
    v.load a 16 = some (v.mem.read a 16) ∧ Rel R L E F v0 (v.setV (vreg d) (v.mem.read a 16)) (s.setx d fun j => s.m (n + j)) := by
  obtain ⟨b, _, q⟩ := X.load _ _ o
  refine ⟨(ldS X h e o).1, h.setx d fun j hj => ?_⟩
  rw [read_byte v.mem a hj, ofNat_at e]; exact (h.mr.o _ (by omega) (q j hj)).symm
theorem stx_link (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) (x : V) {a : Addr} {n : Nat} (e : a.toNat = n) (o : E.wr n 16) :
    v.store a 16 (v.v (vreg x)) = some { v with mem := v.mem.write a 16 (v.v (vreg x)) } ∧
      Rel R L E F v0 { v with mem := v.mem.write a 16 (v.v (vreg x)) } { s with m := put s.m n 16 (s.getx x) } := by
  obtain ⟨p, hw⟩ := stD X h o
  exact ⟨st_ok (p a e), h.wr X e hw _ _ (fun j hj => h.x x j hj) mem_keeps (h.mr.dst X o)⟩

/-! ### Steps of several instructions -/
theorem sim_xorm (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {d a} (o : ok E s (.xorm d a)) {j} (t : trans R L E.size (.xorm d a) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s (.xorm d a)) := by
  simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, k, hk, rfl⟩ := t
  obtain ⟨v', u, e, h', hu, _⟩ := ld_link X ro h o hk
  have h2 := h'.scr ro (.inr rfl) (sz := .x) (w := u)
  have g := xor_eq (gx h2 hr) (show ((v'.write .x .x16 u).read .x .x16).toNat = le s.m (s.ea a) 8 by rw [read_write]; exact hu)
  have h3 := h2.set ro hr (sz := .x) g
  refine ⟨_, by rw [execs_append, e]; rfl, h3.fl (so ?_) no no⟩
  refine (dec_zero _).trans ?_
  congr 1; apply propext
  rw [and_eq rfl rfl, Nat.and_self, show (State.read _ .x r).toNat = _ from gx h3 hr, St.get_set, ite_eq_left rfl]
  exact ⟨fun e => Nat.eq_of_testBit_eq fun i => by have := congrArg (·.testBit i) e; simpa [xor64] using this, fun e => by rw [e, xor64]; exact Nat.xor_self _⟩
theorem poff_eq {d i x b} {a : Addr} (e : poff d i = some x) (ha : a.toNat = (((v.gpr b).toNat + d) % W64).toNat) :
    ∃ k, x = i k ∧ (k % 16 = 0 ∧ k ≤ 1008) ∧ v.gpr b + BitVec.ofNat 64 k = a := by
  unfold poff at e; split at e
  · next c =>
    cases e; refine ⟨_, rfl, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq; rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · cases e
theorem sim_ldx2 (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {d e a} (o : ok E s (.ldx2 d e a)) {j} (t : trans R L E.size (.ldx2 d e a) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s (.ldx2 d e a)) := by
  simp only [trans] at t; split at t
  · next hn =>
    obtain ⟨pre, x, v', a', rfl, e1, r, _, ha, q⟩ := at_eq ro h t
      (P := fun v a x => exec x v = (v.load a 16).bind fun x₁ => (v.load (a + 16) 16).map fun x₂ => (v.setV (vreg d) x₁).setV (vreg e) x₂)
      (fun {v b d x} e a ha => by
        obtain ⟨k, rfl, c, q⟩ := poff_eq (v := v) e ha
        simp only [exec]; rw [ite_eq_left ⟨fun q => hn (vreg_inj.1 q), c⟩, q])
      (fun e => by cases e)
    have b2 := (X.load _ _ o.2).1
    obtain ⟨p1, h1⟩ := ldx_link X r d ha o.1
    obtain ⟨p2, h2⟩ := ldx_link X h1 e (a := a' + 16) (n := s.ea a + 16) (by rw [BitVec.toNat_add, ha, show (16 : Addr).toNat = 16 from rfl]; exact Nat.mod_eq_of_lt (by omega)) o.2
    have p2 : v'.load (a' + 16) 16 = some (v'.mem.read (a' + 16) 16) := p2
    exact ⟨_, by rw [execs_append, e1, Option.bind_some]; simp only [Cpu.execs, q, p1, p2, Option.map_some, Option.bind_some]; rfl,
      Eq.mp (congrArg _ (by cases d <;> rfl)) h2⟩
  · cases t
theorem sim_stx2 (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {a x y} (o : ok E s (.stx2 a x y)) {j} (t : trans R L E.size (.stx2 a x y) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s (.stx2 a x y)) := by
  simp only [trans] at t
  obtain ⟨pre, z, v', a', rfl, e1, r, _, ha, q⟩ := at_eq ro h t
    (P := fun v a z => exec z v = (v.store a 16 (v.v (vreg x))).bind fun u => u.store (a + 16) 16 (v.v (vreg y)))
    (fun {v b d x} e a ha => by
      obtain ⟨k, rfl, c, q⟩ := poff_eq (v := v) e ha
      simp only [exec]; rw [ite_eq_left c, q])
    (fun e => by cases e)
  have b2 := (X.store _ _ o.2).1
  obtain ⟨p1, h1⟩ := stx_link X r x ha o.1
  obtain ⟨p2, h2⟩ := stx_link X h1 y (a := a' + 16) (n := s.ea a + 16) (by rw [BitVec.toNat_add, ha, show (16 : Addr).toNat = 16 from rfl]; exact Nat.mod_eq_of_lt (by omega)) o.2
  rw [(mem_keeps (R := R)).2.1] at h2
  refine ⟨_, ?_, h2⟩
  rw [execs_append, e1, Option.bind_some]; simp only [Cpu.execs, q, p1, Option.bind_some]
  exact Option.bind_eq_some_iff.2 ⟨_, p2, rfl⟩
theorem sim_splat (h : Rel R L E F v0 v s) {r} {j} (t : trans R L E.size (.splat r) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s (.splat r)) := by
  obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.1 t
  have g := h.g _ _ hr
  have b : ∀ j, j < 16 → byteOf (s.get r) (j % 8) = (ofVDwords (v.gpr r') (v.gpr r')).extractLsb' (8 * j) 8 := fun j hj => by
    rw [byteOf_ext g]; ext i hi
    simp only [ofVDwords, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    by_cases c : j < 8
    · rw [ite_eq_left (by omega), Nat.mod_eq_of_lt c]
    · rw [ite_eq_right (by omega), show 8 * (j % 8) + i = 8 * j + i - 64 by omega]
  exact ⟨_, rfl, (((h.setx .x0 b).setx .x1 b).setx .x2 b).setx .x3 b⟩
theorem sim_seen (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {d z w q c} (o : ok E s (.seen d z w q c)) {j} (t : trans R L E.size (.seen d z w q c) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s (.seen d z w q c)) := by
  cases c with
  | none => cases t
  | some c =>
    simp only [trans] at t; split at t
    · next n =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨rc, hc, rw', hw, i, hi, j', hj, rfl⟩ := t
      obtain ⟨r1, rq, h1, hq, rfl⟩ := two_eq hi; obtain ⟨rd, rz, hd, hz, rfl⟩ := two_eq hj
      have k1 : ((v.read .w r1 : BitVec 32) <<< ((v.read .w rq : BitVec 32).toNat % 32)).toNat = bit (s.get q) :=
        bit_eq ((gw h h1).trans (by rw [show s.get .one = 1 from o rfl])) (gw h hq)
      have a1 := h.set ro hc (sz := .w) k1
      obtain ⟨v1, hv⟩ : ∃ x, v.write .w rc ((v.read .w r1 : BitVec 32) <<< ((v.read .w rq : BitVec 32).toNat % 32)) = x := ⟨_, rfl⟩
      rw [hv] at a1
      have G : ∀ m, m ≠ c → (s.set c (bit (s.get q))).get m = s.get m := fun m hm => by rw [St.get_set, ite_eq_right hm]
      have g1 := gw a1 hc; rw [St.get_set, ite_eq_left rfl] at g1
      have l : bit (s.get q) < 2 ^ 32 := k1 ▸ BitVec.isLt _
      rw [Nat.mod_eq_of_lt l] at g1
      have g2 := gw a1 hw; rw [G _ (Ne.symm n.2.2.1)] at g2
      have a2 : Rel R L E F v0 { v1 with nf := (v1.read .w rc &&& v1.read .w rw').msb, zf := decide (v1.read .w rc &&& v1.read .w rw' = 0), c := false, vf := false }
          ((s.set c (bit (s.get q))).fl (some !(s.get w).testBit (s.get q % 32)) none none) := a1.fl (so (tst_bit g1 g2)) no no
      obtain ⟨v2, hv2⟩ : ∃ x : State, { v1 with nf := (v1.read .w rc &&& v1.read .w rw').msb, zf := decide (v1.read .w rc &&& v1.read .w rw' = 0), c := false, vf := false } = x := ⟨_, rfl⟩
      rw [hv2] at a2
      have gd := gx a2 hd; have gz := gx a2 hz
      have z2 : v2.zf = !(s.get w).testBit (s.get q % 32) := a2.zf _ rfl
      rw [get_fl, G _ (Ne.symm n.1)] at gd; rw [get_fl, G _ (Ne.symm n.2.1)] at gz
      have a3 := a2.set ro hd (sz := .x) (w := if CondCode.eq.holds v2 then v2.read .x rz else v2.read .x rd) (n := ent (s.get w) (s.get q) (s.get d) (s.get z)) (by
        unfold ent; simp only [CondCode.holds, z2]
        cases (s.get w).testBit (s.get q % 32) <;> simp only [Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        · exact gz
        · exact gd)
      have g3 := gw a3 hw; have g4 := gw a3 hc
      rw [St.get_set, ite_eq_right n.2.2.2, get_fl, G _ (Ne.symm n.2.2.1)] at g3
      rw [St.get_set, ite_eq_right n.1, get_fl, St.get_set, ite_eq_left rfl, Nat.mod_eq_of_lt l] at g4
      have a4 := (a3.set ro hw (sz := .w) (orw_eq g3 g4)).un
      rw [set_fl (s.set c (bit (s.get q))) d, set_fl ((s.set c (bit (s.get q))).set d (ent (s.get w) (s.get q) (s.get d) (s.get z))) w] at a4
      exact ⟨_, by subst hv hv2; rfl, a4⟩
    · cases t
theorem sim_mark (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {w q c} (o : ok E s (.mark w q c)) {j} (t : trans R L E.size (.mark w q c) = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s (.mark w q c)) := by
  cases c with
  | none => cases t
  | some c =>
    simp only [trans] at t; split at t
    · next n =>
      simp only [Option.bind_eq_some_iff] at t; obtain ⟨rc, hc, rw', hw, hi⟩ := t
      obtain ⟨r1, rq, h1, hq, rfl⟩ := two_eq hi
      have k1 : ((v.read .w r1 : BitVec 32) <<< ((v.read .w rq : BitVec 32).toNat % 32)).toNat = bit (s.get q) :=
        bit_eq ((gw h h1).trans (by rw [show s.get .one = 1 from o rfl])) (gw h hq)
      have a1 := h.set ro hc (sz := .w) k1
      have g1 := gw a1 hc; rw [St.get_set, ite_eq_left rfl] at g1
      have l : bit (s.get q) < 2 ^ 32 := k1 ▸ BitVec.isLt _
      rw [Nat.mod_eq_of_lt l] at g1
      have g2 := gw a1 hw; rw [St.get_set, ite_eq_right (Ne.symm n)] at g2
      exact ⟨_, rfl, (a1.set ro hw (sz := .w) (orw_eq g2 g1)).un⟩
    · cases t

/-- **The link.** What `next` says of an allowed step is what Verified Garbage's `exec` does, without a fault. -/
theorem sim (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (h : Rel R L E F v0 v s) {i : Op A} (o : ok E s i) {j} (t : trans R L E.size i = some j) :
    ∃ v', cpu.execs j v = some v' ∧ Rel R L E F v0 v' (next E s i) := by
  cases i with
  | mov d x =>
    cases x with
    | r a =>
      simp only [trans] at t; split at t
      · next hr hq => cases t; exact one rfl (h.set ro hr (gx h hq))
      · next hr _ => obtain ⟨k, hk, t⟩ := Option.bind_eq_some_iff.1 t; exact slot_get ro X h hr hk t
      · next hd hq => obtain ⟨k, hk, t⟩ := Option.bind_eq_some_iff.1 t; exact slot_put X h hd hk (h.g _ _ hq) t
      · cases t
    | i n =>
      simp only [trans] at t; split at t
      · next hr => obtain ⟨u, e, hu⟩ := movI_eq (v := v) t; exact ⟨_, e, h.set ro hr (sz := .x) hu⟩
      · next hd =>
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨i, hi, k, hk, y, hy, rfl⟩ := t
        obtain ⟨u, e1, hu⟩ := movI_eq (v := v) hi
        obtain ⟨v', e, r⟩ := slot_put X (h.scr ro (.inr rfl) (sz := .x) (w := u)) hd hk (n := n) (by simp only [State.write, ite_true, Size.bits, BitVec.setWidth_eq, hu]) hy
        exact ⟨v', by rw [execs_append, e1]; exact e, r⟩
  | dec d =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 t
    exact one (by simp only [exec]; rfl) (subs_link ro h hr (b := 1#64) (gx h hr) rfl).z
  | add d a x =>
    obtain ⟨r, q, w, y, hr, hq, hw, rfl, e⟩ := bin_eq h t (P := fun r q w y => exec y v = some (v.write .x r (v.read .x q + w))) (fun _ _ _ => rfl)
      (fun _ _ _ hn => by simp only [exec, hn, ite_true]) (fun _ _ _ hn => by simp only [exec, hn, ite_true])
    exact one e (h.set ro hr (sz := .x) (add_eq (gx h hq) hw)).un
  | sub d a x =>
    obtain ⟨r, q, w, y, hr, hq, hw, rfl, e⟩ := bin_eq h t (P := fun r q w y => exec y v = some (v.write .x r (v.read .x q - w))) (fun _ _ _ => rfl)
      (fun _ _ _ hn => by simp only [exec, hn, ite_true]) (fun _ _ _ hn => by simp only [exec, hn, ite_true])
    exact one e (h.set ro hr (sz := .x) (sub_eq (gx h hq) hw)).un
  | subs d a x =>
    obtain ⟨r, q, w, y, hr, hq, hw, rfl, e⟩ := bin_eq h t (P := fun r q w y => exec y v = some (v.addWithCarry .x r (v.read .x q) (~~~w) true)) (fun _ _ _ => rfl)
      (fun _ _ _ hn => by simp only [exec, hn, ite_true]) (fun _ _ _ hn => by simp only [exec, hn, ite_true])
    exact one e (subs_link ro h hr (gx h hq) hw)
  | and d a n =>
    obtain ⟨r, q, x, y, z, hr, hq, rfl, e1, e2⟩ := bits_eq t
    exact one (v' := v.write .x r (v.read .x q &&& decodeBitMask x y z)) (by simp only [exec, e1, ite_true]) (h.set ro hr (sz := .x) (and_eq (gx h hq) e2)).un
  | ands d a n =>
    obtain ⟨r, q, x, y, z, hr, hq, rfl, e1, e2⟩ := bits_eq t
    have g := and_eq (gx h hq) e2
    exact one (by simp only [exec, e1, ite_true]; rfl) ((h.set ro hr (sz := .x) g).fl (so (by rw [dec_zero]; exact congrArg (fun x => decide (x = 0)) g)) no no)
  | or d a x =>
    cases x with
    | r b => obtain ⟨r, q, p, hr, hq, hp, rfl⟩ := three_eq t; exact one rfl (h.set ro hr (sz := .x) (or_eq (gx h hq) (gx h hp))).un
    | i n =>
      obtain ⟨r, q, x, y, z, hr, hq, rfl, e1, e2⟩ := bits_eq t
      exact one (v' := v.write .x r (v.read .x q ||| decodeBitMask x y z)) (by simp only [exec, e1, ite_true]) (h.set ro hr (sz := .x) (or_eq (gx h hq) e2)).un
  | mul d a b => obtain ⟨r, q, p, hr, hq, hp, rfl⟩ := three_eq t; exact one rfl (h.set ro hr (sz := .x) (mul_eq (gx h hq) (gx h hp))).un
  | shl d a n =>
    simp only [trans] at t; split at t
    · next hn =>
      obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      exact one (v' := v.write .x r (v.read .x q <<< n)) (by simp only [exec, Size.bits, hn, ite_true]) (h.set ro hr (sz := .x) (shl_eq (gx h hq) hn)).un
    · cases t
  | shr d a n =>
    simp only [trans] at t; split at t
    · next hn =>
      obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      exact one (v' := v.write .x r (v.read .x q >>> n)) (by simp only [exec, Size.bits, hn, ite_true]) (h.set ro hr (sz := .x) (shr_eq (gx h hq))).un
    · cases t
  | mulw d a b => obtain ⟨r, q, p, hr, hq, hp, rfl⟩ := three_eq t; exact one rfl (h.set ro hr (sz := .w) (mulw_eq (gw h hq) (gw h hp))).un
  | shrw d a n =>
    simp only [trans] at t; split at t
    · next hn =>
      obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      exact one (v' := v.write .w r (v.read .w q >>> n)) (by simp only [exec, Size.bits, hn, ite_true]) (h.set ro hr (sz := .w) (shrw_eq (gw h hq))).un
    · cases t
  | rolw d a n =>
    simp only [trans] at t; split at t
    · next hn =>
      obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      exact one (v' := v.write .w r ((v.read .w q).rotateRight (32 - n))) (by simp only [exec, Size.bits, show 32 - n < 32 by omega, ite_true])
        (h.set ro hr (sz := .w) (rolw_eq (gw h hq) hn.1 hn.2)).un
    · cases t
  | uxtw d a => obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t; exact one rfl (h.set ro hr (sz := .w) ((gw h hq).trans (lo32_eq _).symm))
  | uxth d a =>
    obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
    have g : (v.read .x q).toNat = s.get a := gx h hq
    exact one (v' := v.write .x r (((v.read .x q).extractLsb' 0 16).setWidth 64)) rfl (h.set ro hr (sz := .x) (by
      show (((v.read .x q).extractLsb' 0 16).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, g]; omega))
  | ctz d =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 t
    have g : (v.read .x r).toNat = s.get d := gx h hr
    refine ⟨v.write .x r (v.read .x r).reverse.clz, by simp only [Cpu.execs, exec, Option.bind_some, read_write, write_write], (h.set ro hr (sz := .x) ?_).un⟩
    exact (rbit_clz (x := v.read .x r) (g ▸ o)).trans (congrArg low g)
  | clz d =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 t
    have g : (v.read .x r).toNat = s.get d := gx h hr
    exact one (v' := v.write .x r (v.read .x r).clz) rfl (h.set ro hr (sz := .x) ((clz_high (v.read .x r)).trans (congrArg high g))).un
  | cmp a x =>
    obtain ⟨_, q, w, y, _, hq, hw, rfl, e⟩ := bin_eq h t (P := fun _ q w y => exec y v = some (v.flagsAdd (v.read .x q) (~~~w) true)) (fun _ _ _ => rfl)
      (fun _ _ _ hn => by simp only [exec, hn, ite_true]) (fun _ _ _ hn => by simp only [exec, hn, ite_true])
    exact one e (cmp_link h (gx h hq) hw)
  | cmpw a b => obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t; exact one rfl (cmpw_link h (gw h hr) (gw h hq))
  | cmpm a m =>
    simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨r, hr, k, hk, rfl⟩ := t
    obtain ⟨v', u, e, h', hu, _⟩ := ld_link X ro h o hk
    have h2 := h'.scr ro (.inr rfl) (sz := .x) (w := u)
    have l := le_lt s.m (s.ea m) 4
    refine ⟨_, by rw [execs_append, e]; rfl, cmpw_link h2 (gw h2 hr) ?_⟩
    show (((v'.write .x .x16 u).read .x .x16).setWidth 32).toNat = _
    rw [read_write, BitVec.toNat_setWidth, hu]; exact Nat.mod_eq_of_lt l
  | test a =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 t
    have g := and_eq (gx h hr) (gx h hr); rw [Nat.and_self] at g
    exact one rfl (h.fl (so ((dec_zero _).trans (congrArg (fun x => decide (x = 0)) g))) no no)
  | tst a x =>
    cases x with
    | r b =>
      obtain ⟨r, q, hr, hq, rfl⟩ := two_eq t
      exact one rfl (h.fl (so ((dec_zero _).trans (congrArg (fun x => decide (x = 0)) ((and_eq (gx h hr) (gx h hq)).trans (Nat.and_comm ..))))) no no)
    | i n =>
      simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, t⟩ := t
      obtain ⟨x, y, z, rfl, e1, e2⟩ := bitmask_eq t
      exact one (by simp only [exec, e1, ite_true]; rfl) (h.fl (so ((dec_zero _).trans (congrArg (fun x => decide (x = 0)) ((and_eq (h.g _ _ hr) e2).trans (Nat.and_comm ..))))) no no)
  | splat => exact sim_splat h t
  | csel c d a b =>
    obtain ⟨r, q, p, hr, hq, hp, rfl⟩ := three_eq t
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 o
    have e : (cc c).holds v = x := Option.some.inj (cond h hx)
    simp only [next, hx]
    refine one rfl (h.set ro hr (sz := .x) ?_)
    rw [e]; cases x <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact gx h hp
    · exact gx h hq
  | ld w d a =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, t⟩ := t
    obtain ⟨v', u, e, h', hu, _⟩ := ld_link X ro h o t
    exact ⟨_, e, h'.set ro hr (sz := .x) hu⟩
  | st w a x =>
    obtain ⟨p, hw⟩ := stD X h o
    cases x with
    | r x =>
      simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, t⟩ := t
      obtain ⟨v', a', e, h', ha⟩ := st_link ro h t (ro.no _ _ hr).1 p
      exact ⟨_, e, h'.wr X ha hw _ _ (ext_of (k := s.get x) (by rw [BitVec.toNat_setWidth, h.g _ _ hr])) mem_keeps (h'.mr.dst X o)⟩
    | i n =>
      simp only [trans, Option.bind_eq_some_iff, Option.map_eq_some_iff] at t; obtain ⟨i, hi, k, hk, rfl⟩ := t
      obtain ⟨u, e1, hu⟩ := movI_eq (v := v) hi
      obtain ⟨v', a', e, h', ha⟩ := st_link ro (h.scr ro (.inr rfl) (sz := .x) (w := u)) hk (by decide) p
      refine ⟨_, by rw [execs_append, e1]; exact e, h'.wr X ha hw _ _ (ext_of (k := n) ?_) mem_keeps (h'.mr.dst X o)⟩
      rw [BitVec.toNat_setWidth]; simp only [State.write, ite_true, Size.bits, BitVec.setWidth_eq, hu]
  | xorm => exact sim_xorm ro X h o t
  | ldx d a =>
    simp only [trans] at t
    obtain ⟨pre, x, v', a', rfl, e1, r, _, ha, q⟩ := at_eq ro h t (P := fun v a x => exec x v = (v.load a 16).map (v.setV (vreg d)))
      (fun {v b d x} e a ha => by
        rcases offs_eq (v := v) e (by decide) ha with ⟨k, rfl, q⟩ | ⟨o, rfl, q⟩
        · simp only [exec, q, Option.bind_some]
        · simp only [exec, q])
      (fun e => by cases e)
    obtain ⟨p, r'⟩ := ldx_link X r d ha o
    exact ⟨_, by rw [execs_append, e1, Option.bind_some]; simp only [Cpu.execs, q, p, Option.map_some, Option.bind_some], r'⟩
  | stx a x =>
    simp only [trans] at t
    obtain ⟨pre, y, v', a', rfl, e1, r, _, ha, q⟩ := at_eq ro h t (P := fun v a y => exec y v = v.store a 16 (v.v (vreg x)))
      (fun {v b d x} e a ha => by
        rcases offs_eq (v := v) e (by decide) ha with ⟨k, rfl, q⟩ | ⟨o, rfl, q⟩
        · simp only [exec, q, Option.bind_some]
        · simp only [exec, q])
      (fun e => by cases e)
    obtain ⟨p, r'⟩ := stx_link X r x ha o
    exact ⟨_, by rw [execs_append, e1, Option.bind_some]; simp only [Cpu.execs, q, p, Option.bind_some], r'⟩
  | ldx2 => exact sim_ldx2 ro X h o t
  | stx2 => exact sim_stx2 ro X h o t
  | tget k d b q =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨z, hz, t⟩ := t
    obtain ⟨r, b', q', hr, hb, hq, rfl⟩ := three_eq t
    obtain ⟨e, i⟩ := tab_ea X h hz hb hq o.1 o.2
    have := X.thi k
    have ms := msize_eq hz
    have p : InRegions (v.rd ++ v.wr) (addrR v z b' q' true) z.bytes := ms ▸ in_app (in_reg (h.k.2.1 ▸ X.rtab k (Nat.lt_of_le_of_lt (Nat.zero_le _) o.2)) e (by omega) i (by omega))
    have c : (v.mem.read (addrR v z b' q' true) z.bytes).toNat = s.tab k (s.get q) := by rw [← ms]; exact (mread e _).trans (h.mr.tab k _ o.2)
    refine one (by simp only [exec, ld_ok p, Option.map_some]; rfl) (h.set ro hr (sz := .x) ?_)
    show ((v.mem.read (addrR v z b' q' true) z.bytes).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, c, ← c]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by cases z <;> decide))
  | tput k b q x =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨z, hz, t⟩ := t
    obtain ⟨r, b', q', hr, hb, hq, rfl⟩ := three_eq t
    obtain ⟨e, i⟩ := tab_ea X h hz hb hq o.1 o.2
    have th := X.thi k
    have ms := msize_eq hz
    have p : InRegions v.wr (addrR v z b' q' true) (E.size k) := in_reg (h.k.2.1 ▸ X.rtab k (Nat.lt_of_le_of_lt (Nat.zero_le _) o.2)) e (by omega) i (by omega)
    have g : (v.read .x r).toNat = s.get x := gx h hr
    have mr : Mr L E F _ (next E s (.tput k b q x)) := h.mr.tput X (n := s.get x) o.2
    have keep : (∀ n r, R n = some r → (next E s (.tput k b q x)).get n = s.get n) ∧ (∀ y, (next E s (.tput k b q x)).getx y = s.getx y) ∧
        (next E s (.tput k b q x)).zf = s.zf ∧ (next E s (.tput k b q x)).cf = s.cf ∧ (next E s (.tput k b q x)).lt = s.lt := by cases k <;> exact mem_keeps
    generalize next E s (.tput k b q x) = s' at mr keep ⊢
    rw [ms] at p mr e i th
    refine one (by simp only [exec, st_ok p]; rfl) (h.wr X e (by omega) _ _ (ext_of (k := s.get x) ?_) keep mr)
    rw [BitVec.toNat_setWidth]; exact congrArg (· % _) g
  | seen => exact sim_seen ro X h o t
  | mark => exact sim_mark ro X h o t
  | qput b n x =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, t⟩ := t
    obtain ⟨o1, o2, o3⟩ := o
    have := X.qhi
    have ea : s.ea ⟨b, none, n⟩ = s.get b + n := by simp only [St.ea, St.idx]; omega
    have p : ∀ a' : Addr, a'.toNat = s.ea ⟨b, none, n⟩ → InRegions v.wr a' 4 := fun a' ha =>
      in_reg (h.k.2.1 ▸ X.rseq (by omega)) (ha.trans ea) (by omega) (by omega) (by omega)
    obtain ⟨v', a', e, h', ha⟩ := st_link ro h t (ro.no _ _ hr).1 p
    refine ⟨_, e, h'.wr X (ha.trans ea) (by omega) _ _ (ext_of (k := s.get x) (by rw [BitVec.toNat_setWidth, h.g _ _ hr])) mem_keeps ?_⟩
    have := h'.mr.qput X (i := (s.get b + n - E.q) / 4) (n := s.get x) (by omega)
    rwa [show E.q + 4 * ((s.get b + n - E.q) / 4) = s.get b + n by omega] at this
  | arg d a =>
    simp only [trans, Option.bind_eq_some_iff] at t; obtain ⟨r, hr, t⟩ := t
    obtain ⟨c, rfl⟩ := spAt_eq t
    have := X.l.off a; have := X.top
    have e := sp_ea X h (k := L.g + L.p + L.off a) (n := F + L.p + L.off a) (by omega) (by omega)
    have p : InRegions (v.rd ++ v.wr) (v.sp + BitVec.ofNat 64 (L.g + L.p + L.off a)) 8 := in_appl (in_reg (h.k.1 ▸ X.rarg) e (by omega) (by omega) (by omega))
    refine one (by simp only [exec, c, and_self, ite_true, ld_ok p, Option.map_some]; rfl) (h.set ro hr (sz := .x) ?_)
    rw [BitVec.setWidth_eq]; exact (mread (m := v.mem) e 8).trans (h.mr.arg a)
  | res r x =>
    simp only [trans] at t; split at t
    · next hn =>
      obtain ⟨q, hq, t⟩ := Option.bind_eq_some_iff.1 t
      obtain ⟨c, rfl⟩ := spAt_eq t
      have := X.top
      have e := sp_ea X h (k := L.g + L.p + L.na + r.pos) (n := F + L.p + L.na + r.pos) (by omega) (by omega)
      have p : InRegions v.wr (v.sp + BitVec.ofNat 64 (L.g + L.p + L.na + r.pos)) 8 := in_reg (h.k.2.1 ▸ X.rres) e (by omega) (by omega) (by omega)
      refine one (by simp only [exec, c, and_self, ite_true, st_ok p]; rfl) (h.wr X e (by omega) _ _ (ext_of (k := s.get x) ?_) ?_
        (h.mr.res X hn (by rw [← h.g _ _ hq]; exact BitVec.isLt _)))
      · rw [BitVec.toNat_setWidth]; exact congrArg (· % _) (h.g _ _ hq)
      · cases r <;> exact mem_keeps
    · cases t
  | lea | zero | inc | feat | copy64 | vzeroupper | prefetchw => cases t

/-! ### Runs -/
/-- The machine's state for `v`. -/
def absOf (R : N → Option Reg) (L : Layout A) (E : Env A) (v : State) : St :=
  absSt L E (v.sp.toNat + L.g) (fun n => match R n with | some r => (v.gpr r).toNat | none => 0) (fun x j => (v.v (vreg x)).extractLsb' (8 * j) 8) (mm v.mem)
/-- What the machine's run gives of Verified Garbage's. `ok` and `called` say what a call does, if the function has any. -/
theorem run {Lab : Type} {code : Lab → List (Line (Op A) CC Lab)} (ro : Regs R L) (all : ∀ l, (lines (trans R L E.size) cc (code l)).isSome = true)
    (X : Fx L E (v.sp.toNat + L.g) v.rd v.wr) (arg : ∀ a, le (mm v.mem) (v.sp.toNat + L.g + L.p + L.off a) 8 = E.arg a) {ok : State → Prop} {called : State → State → Prop}
    (call : ∀ {u s}, Rel R L E (v.sp.toNat + L.g) v u s → (machine E).callOk s → ok u ∧ ∀ t, called u t → ∃ s', (machine E).called s s' ∧ Rel R L E (v.sp.toNat + L.g) v t s')
    {Q : St → Prop} {l} (r : Runs (machine E) code Q (code l) (absOf R L E v)) :
    Runs { cpu with callOk := ok, called := called } (linesOf (trans R L E.size) cc code)
      (fun t => ∃ u, Q u ∧ Mr L E (v.sp.toNat + L.g) (mm t.mem) u ∧ t.sp = v.sp ∧ t.gpr .x28 = v.gpr .x28 ∧ t.gpr .x29 = v.gpr .x29) (linesOf (trans R L E.size) cc code l) v :=
  (link (M := { cpu with callOk := ok, called := called }) (R := Rel R L E (v.sp.toNat + L.g) v) (fun h o t => by rw [Cpu.execs_with]; exact sim ro X h o t) (fun h => cond h) call all r
    ⟨fun n r h => by unfold absOf; rw [abs_get, ro.slots n r h]; simp only [h], fun x _ _ => by cases x <;> rfl, no, no, no, rfl, ⟨rfl, rfl, rfl, rfl⟩, abs_mr arg⟩
    (lines_at all l)).mono fun _ ⟨u, q, g⟩ => ⟨u, q, g.mr, BitVec.eq_of_toNat_eq (Nat.add_right_cancel g.sp), g.k.2.2⟩
/-- `decodeBlock`'s calls. -/
theorem Decode.calls (ro : Regs R L) (X : Fx L E F v0.rd v0.wr) (cl : L.Calls) (g8 : L.g = 8) {u s} (h : Rel R L E F v0 u s) (o : (machine E).callOk s) :
    (Decode.cpu L.S).callOk u ∧ ∀ t, (Decode.cpu L.S).called u t → ∃ s', (machine E).called s s' ∧ Rel R L E F v0 t s' := by
  obtain ⟨a, b⟩ := h.mr.call X cl (v := Decode.call u) h.k.1 h.k.2.1 h.sp g8.symm o.2.1 o.2.2
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨s', m, mr, g, x, z, c, l⟩ := b _ ht (fun n => match R n with | some r => (t.gpr r).toNat | none => 0) fun x j => (t.v (vreg x)).extractLsb' (8 * j) 8
  have k := List.cons.inj ht.kept
  exact ⟨s', m, fun n r hn => by rw [g n (ro.slots n r hn)]; simp only [hn], fun d j _ => by rw [x], fun b e => (by rw [z] at e; cases e), fun b e => (by rw [c] at e; cases e),
    fun b e => (by rw [l] at e; cases e), by rw [show t.sp = u.sp from ht.sp]; exact h.sp,
    ⟨ht.rd.trans h.k.1, ht.wr.trans h.k.2.1, k.1.trans h.k.2.2.1, (List.cons.inj k.2).1.trans h.k.2.2.2⟩, mr⟩
end Lz4.ARM64
