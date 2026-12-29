import Lz4.ARM64.XXH32.Listing
import Lz4.XXH32.Spec
/-! The arm64 code of `ChecksumZero` and `update` does what `TCB/XXH32.lean` says. -/
namespace Lz4.ARM64.XXH32
open VG VG.AArch64 Fmt.XXH32 Lz4.XXH32

abbrev G := Reg → BitVec 64
def set (g : G) (r : Reg) (x : BitVec 64) : G := fun r' => if r' = r then x else g r'
theorem set_at (g : G) (r : Reg) (x : BitVec 64) (r' : Reg) : set g r x r' = if r' = r then x else g r' := rfl
/-- `s` has these registers and this memory, and may use what `v` may. -/
def Is (v : State) (g : G) (m : Mem) (s : State) : Prop := s.gpr = g ∧ s.mem = m ∧ s.rd = v.rd ∧ s.wr = v.wr ∧ s.sp = v.sp

theorem read_x (s : State) (r : Reg) : s.read .x r = s.gpr r := BitVec.setWidth_eq _
theorem write_x (s : State) (r : Reg) (x : BitVec 64) : (s.write .x r x).gpr = set s.gpr r x := by
  show set s.gpr r (x.setWidth 64) = _; rw [BitVec.setWidth_eq]

/-- N ≠ V after a comparison is "less than, signed", and below 2^63 also unsigned. -/
theorem less {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ((a + ~~~b + BitVec.ofNat 64 true.toNat).msb != decide ((a + ~~~b + BitVec.ofNat 64 true.toNat).toInt ≠ a.toInt + (~~~b).toInt + (true.toNat : Nat))) = decide (a.toNat < b.toNat) := by
  have e : (a + ~~~b + BitVec.ofNat 64 true.toNat).toNat = (a.toNat + (18446744073709551615 - b.toNat) + 1) % 18446744073709551616 := by
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, Bool.toNat_true]; omega
  have e2 : (~~~b).toNat = 18446744073709551615 - b.toNat := by simp only [BitVec.toNat_not]
  generalize a + ~~~b + BitVec.ofNat 64 true.toNat = r at *
  generalize ~~~b = nb at *
  rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e2, e]
  simp only [Bool.toNat_true]
  generalize a.toNat = x at *; generalize b.toNat = y at *
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
  split <;> split <;> split <;> omega
/-- C after a comparison is "not less than". -/
theorem carry (a b : BitVec 64) : decide (2 ^ 64 ≤ a.toNat + (~~~b).toNat + true.toNat) = !decide (a.toNat < b.toNat) := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_not, ← decide_not]; congr 1; apply propext; simp only [Bool.toNat_true]; omega

section
variable {L : Type} {code : L → List (Ln L)} {Q : State → Prop} {v : State} {c : List (Ln L)} {g : G} {m : Mem}
/-- From every state with these registers and this memory, whatever its flags, `c` runs to `Q`. -/
def W (code : L → List (Ln L)) (Q : State → Prop) (v : State) (c : List (Ln L)) (g : G) (m : Mem) : Prop := ∀ s, Is v g m s → Runs cpu code Q c s

/-! ### One instruction -/
theorem jmp {l : L} (k : W code Q v (code l) g m) : W code Q v (.jmp l :: c) g m := fun s h => .jmp (k s h)
theorem ret (k : ∀ s, Is v g m s → Q s) : W code Q v (.ret :: c) g m := fun s h => .ret (k s h)
/-- An instruction that writes a register. -/
theorem wx {i : VI} {d : Reg} {x : BitVec 64} (e : ∀ s, Is v g m s → vexec i s = some (s.write .x d x)) (k : W code Q v c (set g d x) m) :
    W code Q v (.i i :: c) g m := fun s h => .i (e s h) (k _ ⟨by rw [write_x, h.1], h.2⟩)
theorem ww {i : VI} {d : Reg} {x : BitVec 32} (e : ∀ s, Is v g m s → vexec i s = some (s.write .w d x)) (k : W code Q v c (set g d (x.setWidth 64)) m) :
    W code Q v (.i i :: c) g m := fun s h => .i (e s h) (k _ ⟨by rw [← h.1]; rfl, h.2⟩)
theorem mov {d a : Reg} (k : W code Q v c (set g d (g a)) m) : W code Q v (.i (.vg (.mov d a)) :: c) g m := wx (fun s h => by rw [← h.1, ← read_x]; rfl) k
theorem movZr {d : Reg} (k : W code Q v c (set g d 0) m) : W code Q v (.i (.vg (.movZr d)) :: c) g m := wx (fun _ _ => rfl) k
theorem add {d a b : Reg} (k : W code Q v c (set g d (g a + g b)) m) : W code Q v (.i (.vg (.add .x d a b)) :: c) g m :=
  wx (fun s h => by rw [← h.1, ← read_x, ← read_x]; rfl) k
theorem addImm {d a : Reg} {n : Nat} (hn : n < 4096) (k : W code Q v c (set g d (g a + BitVec.ofNat 64 n)) m) : W code Q v (.i (.vg (.addImm .x d a n)) :: c) g m :=
  wx (fun s h => by rw [← h.1, ← read_x]; exact ite_eq_left hn) k
theorem subImm {d a : Reg} {n : Nat} (hn : n < 4096) (k : W code Q v c (set g d (g a - BitVec.ofNat 64 n)) m) : W code Q v (.i (.vg (.subImm .x d a n)) :: c) g m :=
  wx (fun s h => by rw [← h.1, ← read_x]; exact ite_eq_left hn) k
theorem andImm {d a : Reg} {x y z : Nat} (n : BitVec 64) (hn : decodeBitMaskValid x y z = true ∧ decodeBitMask x y z = n) (k : W code Q v c (set g d (g a &&& n)) m) :
    W code Q v (.i (.vg (.andImm d a x y z)) :: c) g m := wx (fun s h => by rw [← h.1, ← read_x, ← hn.2]; exact ite_eq_left hn.1) k
theorem const_ {d : Reg} (x : BitVec 32) (hx : ((x.setWidth 16).setWidth 64 <<< 0 &&& ~~~((0xFFFF : BitVec 64) <<< 16)) ||| (((x >>> 16).setWidth 16).setWidth 64 <<< 16) = x.setWidth 64)
    (k : W code Q v c (set g d (x.setWidth 64)) m) : W code Q v (const d x ++ c) g m := by
  refine wx (d := d) (x := (x.setWidth 16).setWidth 64 <<< 0) (fun _ _ => rfl) (wx (d := d) (x := x.setWidth 64) (fun s h => ?_) ?_)
  · have e : s.read .x d = (x.setWidth 16).setWidth 64 <<< 0 := by rw [read_x, h.1, set_at, ite_eq_left rfl]
    rw [← hx, ← e]; rfl
  · rwa [show set (set g d _) d (x.setWidth 64) = set g d (x.setWidth 64) by funext r; simp only [set_at]; split <;> rfl]
theorem madd {d a b e : Reg} (k : W code Q v c (set g d (((g e).setWidth 32 + (g a).setWidth 32 * (g b).setWidth 32).setWidth 64)) m) :
    W code Q v (.i (.vg (.madd .w d a b e)) :: c) g m := ww (fun s h => by rw [← h.1]; rfl) k
theorem mul {d a b : Reg} (k : W code Q v c (set g d (((g a).setWidth 32 * (g b).setWidth 32).setWidth 64)) m) :
    W code Q v (.i (.vg (.mul .w d a b)) :: c) g m := ww (fun s h => by rw [← h.1]; rfl) k
theorem addw {d a b : Reg} (k : W code Q v c (set g d (((g a).setWidth 32 + (g b).setWidth 32).setWidth 64)) m) :
    W code Q v (.i (.vg (.add .w d a b)) :: c) g m := ww (fun s h => by rw [← h.1]; rfl) k
/-- By `32 - n` to the right is by `n` to the left. -/
theorem ror {d a : Reg} {n : Nat} (hn : 0 < n ∧ n < 32) (k : W code Q v c (set g d ((((g a).setWidth 32).rotateLeft (32 - n)).setWidth 64)) m) :
    W code Q v (.i (.vg (.ror .w d a n)) :: c) g m := ww (fun s h => by
      rw [← h.1, show ((s.gpr a).setWidth 32).rotateLeft (32 - n) = ((s.gpr a).setWidth 32).rotateRight n by
        rw [BitVec.rotateLeft_def, BitVec.rotateRight_def, Nat.mod_eq_of_lt (show 32 - n < 32 by omega), Nat.mod_eq_of_lt hn.2, show 32 - (32 - n) = n by omega, BitVec.or_comm]]
      exact ite_eq_left hn.2) k
theorem xsh {d : Reg} (hd : d = .x2) {n : Nat} (hn : n < 32) (k : W code Q v c (set g d (((g d).setWidth 32 ^^^ (g d).setWidth 32 >>> n).setWidth 64)) m) :
    W code Q v (xorshift n :: c) g m := by subst hd; exact ww (fun s h => by rw [← h.1]; exact ite_eq_left hn) k

/-! ### Loads and stores -/
theorem load {s : State} (h : Is v g m s) {a : Addr} {n : Nat} (i : InRegions (v.rd ++ v.wr) a n) : s.load a n = some (m.read a n) := by
  rw [State.load, h.2.2.1, h.2.2.2.1, h.2.1, ite_eq_left i]
theorem ldrSp {d : Reg} {o : Nat} (ho : o % 8 = 0 ∧ o < 32768) (i : InRegions (v.rd ++ v.wr) (v.sp + BitVec.ofNat 64 o) 8)
    (k : W code Q v c (set g d (m.readW (v.sp + BitVec.ofNat 64 o) 64)) m) : W code Q v (.i (.vg (.ldrSp d o)) :: c) g m :=
  wx (fun s h => by
    show (if o % 8 = 0 ∧ o < 32768 then _ else _) = _
    rw [ite_eq_left ho, h.2.2.2.2, load h i]; rfl) k
theorem ldpw {a b n : Reg} {o : Nat} (ho : a ≠ b ∧ o % 4 = 0 ∧ o ≤ 252) (i : InRegions (v.rd ++ v.wr) (g n + BitVec.ofNat 64 o) 4)
    (j : InRegions (v.rd ++ v.wr) (g n + BitVec.ofNat 64 o + 4) 4)
    (k : W code Q v c (set (set g a ((m.readW (g n + BitVec.ofNat 64 o) 32).setWidth 64)) b ((m.readW (g n + BitVec.ofNat 64 o + 4) 32).setWidth 64)) m) :
    W code Q v (.i (.ldpw a b n o) :: c) g m := fun s h => .i (s' := (s.write .w a (m.readW (g n + BitVec.ofNat 64 o) 32)).write .w b (m.readW (g n + BitVec.ofNat 64 o + 4) 32)) (by
      show (if a ≠ b ∧ o % 4 = 0 ∧ o ≤ 252 then _ else _) = _
      rw [ite_eq_left ho]; simp only [h.1]; rw [load h i, load h j]; rfl) (k _ ⟨by rw [← h.1]; rfl, h.2⟩)
theorem ldrPost_w {d n : Reg} {o : Nat} (ho : d ≠ n ∧ o < 256) (i : InRegions (v.rd ++ v.wr) (g n) 4)
    (k : W code Q v c (set (set g d ((m.readW (g n) 32).setWidth 64)) n (g n + BitVec.ofNat 64 o)) m) : W code Q v (.i (.vg (.ldrPost .w d n o)) :: c) g m :=
  fun s h => .i (s' := (s.write .x d ((m.readW (g n) 32).setWidth 64)).write .x n (g n + BitVec.ofNat 64 o)) (by
      show (if d ≠ n ∧ o < 256 then _ else _) = _
      rw [ite_eq_left ho]; simp only [h.1]; rw [load h i]
      show some _ = _; simp only [Mem.readW, BitVec.setWidth_eq]) (k _ ⟨by rw [write_x, write_x, h.1], h.2⟩)
theorem ldrPost_b {d n : Reg} {o : Nat} (ho : d ≠ n ∧ o < 256) (i : InRegions (v.rd ++ v.wr) (g n) 1)
    (k : W code Q v c (set (set g d ((m (g n)).setWidth 64)) n (g n + BitVec.ofNat 64 o)) m) : W code Q v (.i (.vg (.ldrPost .b d n o)) :: c) g m :=
  fun s h => .i (s' := (s.write .x d ((m (g n)).setWidth 64)).write .x n (g n + BitVec.ofNat 64 o)) (by
      show (if d ≠ n ∧ o < 256 then _ else _) = _
      rw [ite_eq_left ho]; simp only [h.1]; rw [load h i, show m.read (g n) 1 = m (g n) from BitVec.eq_of_toNat_eq (by simp [Mem.read])]; rfl) (k _ ⟨by rw [write_x, write_x, h.1], h.2⟩)
theorem strwSp {a : Reg} {o : Nat} (ho : o % 4 = 0 ∧ o < 16384) (i : InRegions v.wr (v.sp + BitVec.ofNat 64 o) 4)
    (k : W code Q v c g (m.writeW (v.sp + BitVec.ofNat 64 o) ((g a).setWidth 32))) : W code Q v (.i (.strwSp a o) :: c) g m :=
  fun s h => .i (s' := { s with mem := m.writeW (v.sp + BitVec.ofNat 64 o) ((g a).setWidth 32) }) (by
      show (if o % 4 = 0 ∧ o < 16384 then _ else _) = _
      rw [ite_eq_left ho, State.store, ite_eq_left (by rw [h.2.2.2.1, h.2.2.2.2]; exact i)]
      have q : s.mem.write (s.sp + BitVec.ofNat 64 o) 4 ((s.read .w a).setWidth 32) = m.writeW (v.sp + BitVec.ofNat 64 o) ((g a).setWidth 32) := by
        rw [h.2.1, h.2.2.2.2, ← h.1]; rfl
      rw [q]) (k _ ⟨h.1, rfl, h.2.2⟩)
theorem stpw {a b n : Reg} {o : Nat} (ho : o % 4 = 0 ∧ o ≤ 252) (i : InRegions v.wr (g n + BitVec.ofNat 64 o) 4) (j : InRegions v.wr (g n + BitVec.ofNat 64 o + 4) 4)
    (k : W code Q v c g ((m.writeW (g n + BitVec.ofNat 64 o) ((g a).setWidth 32)).writeW (g n + BitVec.ofNat 64 o + 4) ((g b).setWidth 32))) :
    W code Q v (.i (.stpw a b n o) :: c) g m :=
  fun s h => .i (s' := { s with mem := (m.writeW (g n + BitVec.ofNat 64 o) ((g a).setWidth 32)).writeW (g n + BitVec.ofNat 64 o + 4) ((g b).setWidth 32) }) (by
      show (if o % 4 = 0 ∧ o ≤ 252 then _ else _) = _
      rw [ite_eq_left ho]; simp only [State.store, h.1, h.2.1, h.2.2.2.1]; rw [ite_eq_left i]; simp only [Option.bind_some]; rw [ite_eq_left j]
      simp only [State.read, h.1]; rfl) (k _ ⟨h.1, rfl, h.2.2⟩)

/-! ### A jump, and the comparison before it -/
theorem cbz {a : Reg} {l : L} (t : g a = 0 → W code Q v (code l) g m) (e : g a ≠ 0 → W code Q v c g m) : W code Q v (.jcc (.zero .x a) l :: c) g m := fun s h => by
  by_cases x : g a = 0
  · exact .taken (congrArg some (by rw [read_x, h.1, x]; rfl)) (t x _ h)
  · exact .not (congrArg some (by rw [read_x, h.1]; exact beq_false_of_ne x)) (e x _ h)
theorem cmp_lo {a b : Reg} {l : L} (t : (g a).toNat < (g b).toNat → W code Q v (code l) g m) (e : ¬ (g a).toNat < (g b).toNat → W code Q v c g m) :
    W code Q v (.i (.vg (.cmp a b)) :: .jcc .lo l :: c) g m := fun s h => .i rfl (by
  have f := carry (s.read .x a) (s.read .x b)
  by_cases x : (g a).toNat < (g b).toNat
  · refine .taken (congrArg some ((congrArg (!·) f).trans ?_)) (t x _ h); rw [read_x, read_x, h.1, decide_eq_true x]; rfl
  · refine .not (congrArg some ((congrArg (!·) f).trans ?_)) (e x _ h); rw [read_x, read_x, h.1, decide_eq_false x]; rfl)
theorem cmp_hs {a b : Reg} {l : L} (t : ¬ (g a).toNat < (g b).toNat → W code Q v (code l) g m) (e : (g a).toNat < (g b).toNat → W code Q v c g m) :
    W code Q v (.i (.vg (.cmp a b)) :: .jcc .hs l :: c) g m := fun s h => .i rfl (by
  have f := carry (s.read .x a) (s.read .x b)
  by_cases x : (g a).toNat < (g b).toNat
  · refine .not (congrArg some (f.trans ?_)) (e x _ h); rw [read_x, read_x, h.1, decide_eq_true x]; rfl
  · refine .taken (congrArg some (f.trans ?_)) (t x _ h); rw [read_x, read_x, h.1, decide_eq_false x]; rfl)
theorem cmpImm_lt {a : Reg} {n : Nat} (hn : n < 4096) {l : L} (ha : (g a).toNat < 2 ^ 63) (t : (g a).toNat < n → W code Q v (code l) g m) (e : ¬ (g a).toNat < n → W code Q v c g m) :
    W code Q v (.i (.vg (.cmpImm a n)) :: .jcc .lt l :: c) g m := fun s h => .i (ite_eq_left hn) (by
  have en : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have f := less (a := s.read .x a) (b := BitVec.ofNat 64 n) (by rw [read_x, h.1]; exact ha) (by omega)
  rw [en, read_x, h.1] at f
  by_cases x : (g a).toNat < n
  · refine .taken (congrArg some (Eq.trans ?_ (f.trans (decide_eq_true x)))) (t x _ h); rw [← h.1, ← read_x]; rfl
  · refine .not (congrArg some (Eq.trans ?_ (f.trans (decide_eq_false x)))) (e x _ h); rw [← h.1, ← read_x]; rfl)

/-! ### A stripe, and the loop over them -/
def lanesOf (g : G) : Lanes := ⟨(g .x2).setWidth 32, (g .x3).setWidth 32, (g .x4).setWidth 32, (g .x5).setWidth 32⟩
/-- The registers that a stripe leaves as they were. -/
def kept : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30]
def Same (g g' : G) : Prop := ∀ r ∈ kept, g' r = g r
/-- The first two primes are in their registers. -/
def Primes (g : G) : Prop := (g .x11).setWidth 32 = p1 ∧ (g .x12).setWidth 32 = p2
theorem Primes.same {g g' : G} (h : Primes g) (s : Same g g') : Primes g' := by unfold Primes; rw [s _ (by simp [kept]), s _ (by simp [kept])]; exact h

theorem round_run (pr : Primes g) (h : Rd (v.rd ++ v.wr) (g .x0) 16)
    (k : ∀ g', Same g g' → g' .x0 = g .x0 + 16 → lanesOf g' = step m (g .x0) (lanesOf g) → W code Q v c g' m) : W code Q v (round ++ c) g m := by
  have h4 : InRegions (v.rd ++ v.wr) (g .x0 + BitVec.ofNat 64 0 + 4) 4 := by have := h 4 4 (by omega); simpa [BitVec.add_assoc] using this
  have h12 : InRegions (v.rd ++ v.wr) (g .x0 + BitVec.ofNat 64 8 + 4) 4 := by have := h 12 4 (by omega); simpa [BitVec.add_assoc] using this
  refine ldpw (by decide) (h 0 4 (by omega)) h4 <| ldpw (by decide) (h 8 4 (by omega)) h12 <| addImm (by decide) <| madd <| madd <| madd <| madd <|
    ror (by decide) <| ror (by decide) <| ror (by decide) <| ror (by decide) <| mul <| mul <| mul <| mul <| k _ ?_ ?_ ?_
  · intro r hr; simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
  · simp [set_at]
  · simp only [lanesOf, step, Fmt.XXH32.round, set_at, reduceCtorEq, ite_true, ite_false, w32, pr.1, pr.2]
    simp [BitVec.add_assoc]

theorem loop_run {l : L} (hl : code l = loop l c) {n : Nat} : ∀ {g : G}, 16 ≤ n → Primes g →
    (g .x0).toNat + n < 2 ^ 48 → g .x10 = g .x0 + BitVec.ofNat 64 (n / 16 * 16) → Rd (v.rd ++ v.wr) (g .x0) n →
    (∀ g', Same g g' → g' .x0 = g .x0 + BitVec.ofNat 64 (n / 16 * 16) → lanesOf g' = lanes m (g .x0) n (lanesOf g) → W code Q v c g' m) → W code Q v (code l) g m := by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro g h16 pr lo end_ rd k
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 16 := ⟨n - 16, by omega⟩
  rw [hl]; refine round_run pr (fun k w kw => rd k w (by omega)) fun g' same x0 ln => cmp_lo (fun lt => ?_) fun ge => ?_
  all_goals have hE : g' .x10 = g .x10 := same _ (by simp [kept])
  all_goals have dv : (j + 16) / 16 * 16 = j / 16 * 16 + 16 := by omega
  · rw [hE, end_, x0, dv] at lt
    have : 16 ≤ j := by
      rcases Nat.lt_or_ge j 16 with c | c
      · rw [show j / 16 * 16 = 0 by omega] at lt; bv_omega
      · exact c
    refine ih j (by omega) this (pr.same same) (by rw [x0]; bv_omega) (by rw [hE, end_, x0, dv]; bv_omega) (by rw [x0]; exact Rd.add 16 rd) fun g'' s'' r'' l'' => k g'' ?_ ?_ ?_
    · intro r hr; rw [s'' r hr, same r hr]
    · rw [r'', x0, dv]; bv_omega
    · rw [l'', x0, ln, lanes_step]
  · rw [hE, end_, x0, dv] at ge
    have : j < 16 := by
      rcases Nat.lt_or_ge j 16 with c | c
      · exact c
      · exfalso; apply ge; have : 16 ≤ j / 16 * 16 := by omega
        have : j / 16 * 16 ≤ j := by omega
        bv_omega
    refine k _ same ?_ ?_
    · rw [x0, dv, show j / 16 * 16 = 0 by omega]; rfl
    · rw [lanes_step, lanes_short this, ln]
end
/-- An argument may be read. -/
theorem arg {v : State} {len : Nat} (h : ⟨(call v).fp 0, len⟩ ∈ v.rd) (l : len < 4096) (k : Nat) (hk : k + 8 ≤ len) :
    InRegions (v.rd ++ v.wr) (v.sp + BitVec.ofNat 64 (8 + k)) 8 := by
  have := Rd.of (rs := v.rd ++ v.wr) (List.mem_append_left _ h) (by omega) k 8 hk
  rwa [Call.fp, BitVec.add_assoc, ← BitVec.ofNat_add] at this
theorem len32 (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
/-- The registers that Go must have back. -/
def Back (v : State) (g : G) : Prop := g .x28 = v.gpr .x28 ∧ g .x29 = v.gpr .x29 ∧ g .x30 = v.gpr .x30

/-! ### `ChecksumZero` -/
section
variable {Q : State → Prop} {v : State} {m : Mem}
/-- All five primes are in their registers. -/
def Primes5 (g : G) : Prop := Primes g ∧ (g .x13).setWidth 32 = p3 ∧ (g .x14).setWidth 32 = p4 ∧ (g .x15).setWidth 32 = p5
/-- What the loops at the end leave as it was. -/
def Same2 (g g' : G) : Prop := ∀ r ∈ [Reg.x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30], g' r = g r
theorem sub2 : ∀ r ∈ [Reg.x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30], r ∈ kept := by decide
theorem Same2.primes {g g' : G} (s : Same2 g g') (h : Primes5 g) : Primes5 g' := by
  unfold Primes5 Primes; rw [s _ (by simp), s _ (by simp), s _ (by simp), s _ (by simp), s _ (by simp)]; exact h
theorem Same2.back {g g' : G} (s : Same2 g g') (h : Back v g) : Back v g' := by unfold Back; rw [s _ (by simp), s _ (by simp), s _ (by simp)]; exact h

theorem tail1_run {n : Nat} : ∀ {g : G}, n < 4 → Primes5 g → Back v g → g .x1 = BitVec.ofNat 64 n → Rd (v.rd ++ v.wr) (g .x0) n →
    (∀ g', Primes5 g' → Back v g' → (g' .x2).setWidth 32 = tail ((g .x2).setWidth 32) (bytes m (g .x0) n) → W zero Q v (zero .L_avalanche) g' m) →
    W zero Q v (zero .L_tail1) g m := by
  induction n with
  | zero => intro g _ pr ba hn _ k; exact cbz (fun _ => k g pr ba rfl) fun h => absurd hn h
  | succ n ih =>
    intro g l pr ba hn rd k
    refine cbz (fun h => absurd (hn ▸ h) (by bv_omega)) fun _ => ldrPost_b (by decide) (rd.zero (by omega)) <| madd <| ror (by decide) <| mul <| subImm (by decide) <| jmp <| ?_
    generalize hq : set _ .x1 _ = g1
    have s : Same2 g g1 := by
      subst hq; intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
    refine ih (by omega) (s.primes pr) (s.back ba) ?_ ?_ ?_
    · subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, hn]; bv_omega
    · subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false]; exact Rd.add 1 rd
    · intro g' h1 h2 h3
      subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, w32] at h3
      refine k g' h1 h2 ?_
      rw [h3, tail_1 (by omega), pr.1.1, pr.2.2.2]; simp
theorem tail4_run {n : Nat} : ∀ {g : G}, n < 2 ^ 48 → Primes5 g → Back v g → g .x1 = BitVec.ofNat 64 n → Rd (v.rd ++ v.wr) (g .x0) n →
    (∀ g', Primes5 g' → Back v g' → (g' .x2).setWidth 32 = tail ((g .x2).setWidth 32) (bytes m (g .x0) n) → W zero Q v (zero .L_avalanche) g' m) →
    W zero Q v (zero .L_tail4) g m := by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro g l pr ba hn rd k
  have e : (g .x1).toNat = n := by rw [hn, BitVec.toNat_ofNat]; omega
  refine cmpImm_lt (by decide) (by omega) (fun h => ?_) fun h => ?_
  all_goals rw [e] at h
  · exact tail1_run h pr ba hn rd k
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    refine ldrPost_w (by decide) (rd.zero (by omega)) <| madd <| ror (by decide) <| mul <| subImm (by decide) <| jmp <| ?_
    generalize hq : set _ .x1 _ = g1
    have s : Same2 g g1 := by
      subst hq; intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
    refine ih j (by omega) (by omega) (s.primes pr) (s.back ba) ?_ ?_ ?_
    · subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, hn]; bv_omega
    · subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false]; exact Rd.add 4 rd
    · intro g' h1 h2 h3
      subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, w32] at h3
      refine k g' h1 h2 ?_
      rw [h3, tail_4, pr.2.1, pr.2.2.1]; rfl
end

theorem avalanche_run {v : State} {p : Addr} {n : Nat} (h : Zero.At (call v) p n) {g : G} (pr : Primes5 g) (ba : Back v g)
    (e : (avalanche ((g .x2).setWidth 32)).toNat = Fmt.xxh32 (bytes v.mem p n)) :
    W zero (fun t => Zero.Done (call v) (call t) p n) v (zero .L_avalanche) g v.mem := by
  refine xsh rfl (by decide) <| mul <| xsh rfl (by decide) <| mul <| xsh rfl (by decide) <| strwSp (by decide) ?_ <| ret ?_
  · rw [show v.wr = _ from h.wr]; exact ⟨_, List.mem_singleton_self _, by simp [Region.Contains, Call.fp]⟩
  · rintro s ⟨r, mm, _, _, sp⟩
    simp only [set_at, reduceCtorEq, ite_true, ite_false, w32, pr.1.2, pr.2.1] at mm
    have mm : s.mem = v.mem.writeW ((call v).fp 24) (avalanche ((g .x2).setWidth 32)) := mm
    refine ⟨⟨fun x o _ => ?_, sp, ?_⟩, ?_⟩
    · show s.mem x = v.mem x
      rw [mm, write_at, ite_eq_right]
      have := o _ (h.wr ▸ List.mem_singleton_self _); simp only [Region.Contains] at this; omega
    · show [s.gpr .x28, s.gpr .x29, s.gpr .x30] = [v.gpr .x28, v.gpr .x29, v.gpr .x30]; rw [r, ← ba.1, ← ba.2.1, ← ba.2.2]; rfl
    · show (s.mem.readW (s.sp + _) 32).toNat = _
      rw [sp, mm]; rw [← e]; exact congrArg BitVec.toNat (read_same ..)

theorem ChecksumZero_vg : ∀ v p n, Zero.At (call v) p n → Runs cpu zero (fun t => Zero.Done (call v) (call t) p n) (zero .L_entry) v := by
  intro v p n h
  suffices W zero (fun t => Zero.Done (call v) (call t) p n) v (zero .L_entry) v.gpr v.mem from this v ⟨rfl, rfl, rfl, rfl, rfl⟩
  have low := h.low
  have rd : Rd (v.rd ++ v.wr) p n := Rd.of (by rw [show v.rd = _ from h.rd]; simp) (by omega)
  have a := arg (v := v) (len := 24) (by rw [show v.rd = _ from h.rd]; simp) (by decide)
  have a0 : v.mem.readW (v.sp + BitVec.ofNat 64 8) 64 = p := h.args.1
  have a8 : v.mem.readW (v.sp + BitVec.ofNat 64 16) 64 = BitVec.ofNat 64 n := h.args.2
  have en : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  refine ldrSp (by decide) (a 0 (by decide)) <| ldrSp (by decide) (a 8 (by decide)) <| const_ p1 (by decide) <| const_ p2 (by decide) <| const_ p3 (by decide) <|
    const_ p4 (by decide) <| const_ p5 (by decide) <| mov ?_
  rw [a0, a8]
  generalize hg : set _ .x16 _ = g
  have pr : Primes5 g := by subst hg; simp [Primes5, Primes, set_at]
  have ba : Back v g := by subst hg; simp [Back, set_at]
  have x0 : g .x0 = p := by subst hg; simp [set_at]
  have x1 : g .x1 = BitVec.ofNat 64 n := by subst hg; simp [set_at]
  have x16 : g .x16 = BitVec.ofNat 64 n := by subst hg; simp [set_at]
  refine cmpImm_lt (by decide) (by rw [x1]; omega) (fun lt => ?_) fun ge => ?_
  · rw [x1, en] at lt
    refine addw <| jmp <| ?_
    generalize hq : set _ .x2 _ = g1
    have s : Same2 g g1 := by
      subst hq; intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
    refine tail4_run (n := n) (by omega) (s.primes pr) (s.back ba) ?_ ?_ fun g' pr' ba' h3 => avalanche_run h pr' ba' ?_
    · subst hq; simpa [set_at] using x1
    · subst hq; simpa [set_at, x0] using rd
    · subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, w32, x16, x0, len32, pr.2.2.2] at h3
      rw [h3, hash_short lt, BitVec.add_comm p5]
  · rw [x1, en] at ge
    refine const_ (p1 + p2) (by decide) <| const_ p2 (by decide) <| movZr <| const_ (0 - p1) (by decide) <| andImm (-16) (by decide) <| add <| andImm 15 (by decide) <| jmp <| ?_
    generalize hg1 : set _ .x1 _ = g1
    have s1 : Same2 g g1 := by
      subst hg1; intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
    have y0 : g1 .x0 = p := by subst hg1; simp [set_at, x0]
    have y1 : g1 .x1 = BitVec.ofNat 64 (n % 16) := by subst hg1; simp only [set_at, reduceCtorEq, ite_true, ite_false, x1]; rw [low4, en]
    have y10 : g1 .x10 = p + BitVec.ofNat 64 (n / 16 * 16) := by subst hg1; simp only [set_at, reduceCtorEq, ite_true, ite_false, x1, x0]; rw [high, en]
    have y16 : g1 .x16 = BitVec.ofNat 64 n := by subst hg1; simp [set_at, x16]
    have st : lanesOf g1 = start := by subst hg1; simp [lanesOf, set_at, start]
    refine loop_run (n := n) rfl (by omega) (s1.primes pr).1 (by rw [y0]; exact low) (by rw [y10, y0]) (by rw [y0]; exact rd) fun g2 s2 z0 ln =>
      ror (by decide) <| ror (by decide) <| ror (by decide) <| ror (by decide) <| addw <| addw <| addw <| addw <| jmp <| ?_
    generalize hq : set _ .x2 _ = g3
    have s3 : Same2 g1 g3 := by
      subst hq; intro r hr; rw [← s2 r (sub2 r hr)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
    refine tail4_run (n := n % 16) (by omega) (s3.primes (s1.primes pr)) (s3.back (s1.back ba)) ?_ ?_ fun g' pr' ba' h3 => avalanche_run h pr' ba' ?_
    · subst hq; simp only [set_at, reduceCtorEq, ite_false]; rw [s2 _ (by simp [kept]), y1]
    · subst hq; simp only [set_at, reduceCtorEq, ite_false]; rw [z0, y0]; exact fun k w kw => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact rd _ _ (by omega)
    · subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, w32] at h3
      rw [h3, z0, y0, s2 .x16 (by simp [kept]), y16, len32, hash_long (by omega), ← st, ← y0, ← ln]; rfl

/-! ### `update` -/
section
variable {v : State} {a buf p : Addr} {n : Nat} (h : Update.At (call v) a buf p n) {g : G} (ba : Back v g)
abbrev UQ (v : State) (a buf p : Addr) (n : Nat) (t : State) : Prop := Update.Done (call v) (call t) a buf p n
include h
theorem args (k : Nat) (hk : k + 8 ≤ 32) : InRegions (v.rd ++ v.wr) (v.sp + BitVec.ofNat 64 (8 + k)) 8 :=
  arg (len := 32) (by rw [show v.rd = _ from h.rd]; simp) (by decide) k hk
include ba

theorem store_run (e : lanesOf g = let s := bytes v.mem buf (bufLen buf) ++ bytes v.mem p n; (stripes s.length (lanesAt v.mem a) s).1) :
    W update (UQ v a buf p n) v (update .L_store) g v.mem := by
  have wr : v.wr = [⟨a, 16⟩] := h.wr
  have a0 : v.mem.readW (v.sp + BitVec.ofNat 64 8) 64 = a := h.args.1
  have rd : Rd v.wr a 16 := Rd.of (by rw [wr]; simp) (by omega)
  refine ldrSp (by decide) (args h 0 (by decide)) ?_
  rw [a0]
  refine stpw (by decide) (rd 0 4 (by decide)) ?_ <| stpw (by decide) (rd 8 4 (by decide)) ?_ <| ret ?_
  · have := rd 4 4 (by decide); simpa [set_at, BitVec.add_assoc] using this
  · have := rd 12 4 (by decide); simpa [set_at, BitVec.add_assoc] using this
  rintro s ⟨r, mm, _, _, sp⟩
  have mm : s.mem = putLanes v.mem a (lanesOf g) := by
    rw [mm]; simp only [set_at, reduceCtorEq, ite_true, ite_false, putLanes, lanesOf]; simp [BitVec.add_assoc]
  refine ⟨⟨fun x o _ => ?_, sp, ?_⟩, ?_⟩
  · show s.mem x = v.mem x
    rw [mm]; exact put_other _ _ _ (o _ (h.wr ▸ List.mem_singleton_self _))
  · show [s.gpr .x28, s.gpr .x29, s.gpr .x30] = [v.gpr .x28, v.gpr .x29, v.gpr .x30]; rw [r, ← ba.1, ← ba.2.1, ← ba.2.2]; rfl
  · show lanesAt s.mem a = _; rw [mm, lanesAt_put]; exact e

theorem blocks_run (pr : Primes g) (hp : g .x0 = p) (hn : g .x1 = BitVec.ofNat 64 n)
    (e : lanes v.mem p n (lanesOf g) = let s := bytes v.mem buf (bufLen buf) ++ bytes v.mem p n; (stripes s.length (lanesAt v.mem a) s).1) :
    W update (UQ v a buf p n) v (update .L_blocks) g v.mem := by
  have low : p.toNat + n < 2 ^ 48 := h.low
  have rd : Rd (v.rd ++ v.wr) p n := Rd.of (by rw [show v.rd = _ from h.rd]; simp) (by omega)
  refine andImm (-16) (by decide) <| add ?_
  generalize hq : set _ .x10 _ = g1
  have en : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have x10 : g1 .x10 = p + BitVec.ofNat 64 (n / 16 * 16) := by subst hq; simp only [set_at, reduceCtorEq, ite_true, ite_false, hn, hp]; rw [high, en]
  have x0 : g1 .x0 = p := by subst hq; simpa [set_at] using hp
  have ba1 : Back v g1 := by subst hq; simpa [Back, set_at] using ba
  have pr1 : Primes g1 := by subst hq; simpa [Primes, set_at] using pr
  have ln : lanesOf g1 = lanesOf g := by subst hq; simp [lanesOf, set_at]
  have le : n / 16 * 16 ≤ n := by omega
  refine cmp_hs (fun ge => ?_) fun lt => jmp <| loop_run (n := n) rfl ?_ pr1 (by rw [x0]; exact low) (by rw [x10, x0]) (by rw [x0]; exact rd) fun g' h1 _ h3 => jmp <| store_run h ?_ ?_
  · rw [x10, x0] at ge
    refine store_run h ba1 ?_
    rw [← e, ln, lanes_short]
    rcases Nat.lt_or_ge n 16 with c | c
    · exact c
    · exfalso; apply ge; have : 16 ≤ n / 16 * 16 := by omega
      bv_omega
  · rw [x10, x0] at lt
    refine Nat.le_of_not_lt fun l => ?_
    rw [show n / 16 * 16 = 0 by omega] at lt; simp at lt
  · unfold Back; rw [h1 _ (by simp [kept]), h1 _ (by simp [kept]), h1 _ (by simp [kept])]; exact ba1
  · rw [h3, x0, ln]; exact e
end

theorem update_vg : ∀ v a buf p n, Update.At (call v) a buf p n → Runs cpu update (fun t => Update.Done (call v) (call t) a buf p n) (update .L_entry) v := by
  intro v a buf p n h
  suffices W update (UQ v a buf p n) v (update .L_entry) v.gpr v.mem from this v ⟨rfl, rfl, rfl, rfl, rfl⟩
  have a0 : v.mem.readW (v.sp + BitVec.ofNat 64 8) 64 = a := h.args.1
  have a8 : v.mem.readW (v.sp + BitVec.ofNat 64 16) 64 = buf := h.args.2.1
  have a16 : v.mem.readW (v.sp + BitVec.ofNat 64 24) 64 = p := h.args.2.2.1
  have a24 : v.mem.readW (v.sp + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 n := h.args.2.2.2
  have ra : Rd (v.rd ++ v.wr) a 16 := Rd.of (by rw [show v.wr = _ from h.wr]; simp) (by omega)
  refine ldrSp (by decide) (args h 0 (by decide)) <| ldrSp (by decide) (args h 8 (by decide)) <| ldrSp (by decide) (args h 16 (by decide)) <|
    ldrSp (by decide) (args h 24 (by decide)) <| const_ p1 (by decide) <| const_ p2 (by decide) ?_
  rw [a0, a8, a16, a24]
  refine ldpw (by decide) (ra 0 4 (by decide)) ?_ <| ldpw (by decide) (ra 8 4 (by decide)) ?_ ?_
  · have := ra 4 4 (by decide); simpa [set_at, BitVec.add_assoc] using this
  · have := ra 12 4 (by decide); simpa [set_at, BitVec.add_assoc] using this
  generalize hq : set _ .x5 _ = g
  have pr : Primes g := by subst hq; simp [Primes, set_at]
  have ba : Back v g := by subst hq; simp [Back, set_at]
  have x0 : g .x0 = p := by subst hq; simp [set_at]
  have x1 : g .x1 = BitVec.ofNat 64 n := by subst hq; simp [set_at]
  have x17 : g .x17 = buf := by subst hq; simp [set_at]
  have ln : lanesOf g = lanesAt v.mem a := by subst hq; simp [lanesOf, lanesAt, set_at, BitVec.add_assoc]
  clear hq
  refine cbz (fun z => ?_) fun nz => mov <| mov ?_
  · rw [x17] at z
    refine blocks_run h ba pr x0 x1 ?_
    rw [show bufLen buf = 0 by rw [z]; rfl]; dsimp only; rw [update_nil, ln]
  · rw [x17] at nz
    have b16 : bufLen buf = 16 := ite_eq_right nz
    generalize hq : set _ .x0 _ = g1
    have pr1 : Primes g1 := by subst hq; simpa [Primes, set_at] using pr
    have ba1 : Back v g1 := by subst hq; simpa [Back, set_at] using ba
    have y0 : g1 .x0 = buf := by subst hq; simpa [set_at] using x17
    have y1 : g1 .x1 = BitVec.ofNat 64 n := by subst hq; simpa [set_at] using x1
    have y16 : g1 .x16 = p := by subst hq; simpa [set_at] using x0
    have ln1 : lanesOf g1 = lanesAt v.mem a := by rw [← ln]; subst hq; simp [lanesOf, set_at]
    refine round_run pr1 (by rw [y0]; exact Rd.of (by rw [show v.rd = _ from h.rd, b16]; simp) (by omega)) fun g2 s2 _ l2 => mov <| jmp <| ?_
    have ba2 : Back v g2 := by unfold Back; rw [s2 _ (by simp [kept]), s2 _ (by simp [kept]), s2 _ (by simp [kept])]; exact ba1
    have pr2 := pr1.same s2
    refine blocks_run h ?_ ?_ ?_ ?_ ?_
    · simpa [Back, set_at] using ba2
    · simpa [Primes, set_at] using pr2
    · simp only [set_at, ite_true]; rw [s2 _ (by simp [kept]), y16]
    · simp only [set_at, reduceCtorEq, ite_false]; rw [s2 _ (by simp [kept]), y1]
    · rw [b16]; dsimp only; rw [update_buf, ← ln1, ← y0, ← l2]; simp [lanesOf, set_at]
end Lz4.ARM64.XXH32
