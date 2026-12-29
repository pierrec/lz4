import Lz4.AMD64.XXH32.Listing
import Lz4.XXH32.Spec
/-! The amd64 code of `ChecksumZero` and `update` does what `TCB/XXH32.lean` says. -/
namespace Lz4.AMD64.XXH32
open VG VG.X86_64 Fmt.XXH32 Lz4.XXH32

abbrev G := Reg → BitVec 64
def set (g : G) (r : Reg) (x : BitVec 64) : G := fun r' => if r' = r then x else g r'
theorem set_at (g : G) (r : Reg) (x : BitVec 64) (r' : Reg) : set g r x r' = if r' = r then x else g r' := rfl
/-- `s` has these registers and this memory, and may use what `v` may. -/
def Is (v : State) (g : G) (m : Mem) (s : State) : Prop := s.gpr = g ∧ s.mem = m ∧ s.rd = v.rd ∧ s.wr = v.wr

section
variable {L : Type} {code : L → List (Ln L)} {Q : State → Prop} {v : State} {c : List (Ln L)} {g : G} {m : Mem}
/-- From every state with these registers and this memory, whatever its flags, `c` runs to `Q`. -/
def W (code : L → List (Ln L)) (Q : State → Prop) (v : State) (c : List (Ln L)) (g : G) (m : Mem) : Prop := ∀ s, Is v g m s → Runs cpu code Q c s

/-! ### One instruction -/
theorem jmp {l : L} (k : W code Q v (code l) g m) : W code Q v (.jmp l :: c) g m := fun s h => .jmp (k s h)
theorem mov {d a : Reg} (k : W code Q v c (set g d (g a)) m) : W code Q v (.i (.vg (.mov d (.reg a))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem mov32 {d a : Reg} (k : W code Q v c (set g d (((g a).setWidth 32).setWidth 64)) m) : W code Q v (.i (.vg (.mov32 d (.reg a))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem mov32i {d : Reg} {n : BitVec 32} (k : W code Q v c (set g d (n.setWidth 64)) m) : W code Q v (.i (.vg (.mov32 d (.imm n))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem ld {d b : Reg} {o : Int} (h : InRegions (v.rd ++ v.wr) (g b + BitVec.ofInt 64 o) 8) (k : W code Q v c (set g d (m.readW (g b + BitVec.ofInt 64 o) 64)) m) :
    W code Q v (.i (.vg (.mov d (.mem (at_ b o)))) :: c) g m :=
  fun s ⟨rfl, rfl, r, w⟩ => .i (s' := s.setReg d (s.mem.readW (s.gpr b + BitVec.ofInt 64 o) 64))
    (by show (s.load64 (s.gpr b + BitVec.ofInt 64 o)).map _ = _; rw [State.load64, r, w, ite_eq_left h]; rfl) (k _ ⟨rfl, rfl, r, w⟩)
theorem ld32 {d b : Reg} {o : Int} (h : InRegions (v.rd ++ v.wr) (g b + BitVec.ofInt 64 o) 4)
    (k : W code Q v c (set g d ((m.readW (g b + BitVec.ofInt 64 o) 32).setWidth 64)) m) : W code Q v (.i (.vg (.mov32 d (.mem (at_ b o)))) :: c) g m :=
  fun s ⟨rfl, rfl, r, w⟩ => .i (s' := s.setReg32 d (s.mem.readW (s.gpr b + BitVec.ofInt 64 o) 32))
    (by show (s.load32 (s.gpr b + BitVec.ofInt 64 o)).map _ = _; rw [State.load32, r, w, ite_eq_left h]; rfl) (k _ ⟨rfl, rfl, r, w⟩)
theorem ld8 {d b : Reg} {o : Int} (h : InRegions (v.rd ++ v.wr) (g b + BitVec.ofInt 64 o) 1)
    (k : W code Q v c (set g d ((m (g b + BitVec.ofInt 64 o)).setWidth 64)) m) : W code Q v (.i (.vg (.movzx8 d (at_ b o))) :: c) g m :=
  fun s ⟨rfl, rfl, r, w⟩ => .i (s' := s.setReg d ((s.mem (s.gpr b + BitVec.ofInt 64 o)).setWidth 64))
    (by show (s.load8 (s.gpr b + BitVec.ofInt 64 o)).map _ = _; rw [State.load8, r, w, ite_eq_left h]; rfl) (k _ ⟨rfl, rfl, r, w⟩)
theorem st32 {a b : Reg} {o : Int} (h : InRegions v.wr (g b + BitVec.ofInt 64 o) 4) (k : W code Q v c g (m.writeW (g b + BitVec.ofInt 64 o) ((g a).setWidth 32))) :
    W code Q v (.i (.vg (.store32 (at_ b o) a)) :: c) g m :=
  fun s ⟨rfl, rfl, r, w⟩ => .i (s' := { s with mem := s.mem.writeW (s.gpr b + BitVec.ofInt 64 o) ((s.gpr a).setWidth 32) })
    (by show s.store32 (s.gpr b + BitVec.ofInt 64 o) _ = _; rw [State.store32, w, ite_eq_left h]) (k _ ⟨rfl, rfl, r, w⟩)
theorem imul3w {d a : Reg} {n : BitVec 32} (k : W code Q v c (set g d (((g a).setWidth 32 * n).setWidth 64)) m) : W code Q v (.i (.imul3w d a n) :: c) g m :=
  fun s ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨by
    show set s.gpr d _ = _; rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt], rfl, r, w⟩)
theorem add32 {d a : Reg} (k : W code Q v c (set g d (((g d).setWidth 32 + (g a).setWidth 32).setWidth 64)) m) : W code Q v (.i (.vg (.alu32 .add d (.reg a))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem add32i {d : Reg} {n : BitVec 32} (k : W code Q v c (set g d (((g d).setWidth 32 + n).setWidth 64)) m) : W code Q v (.i (.vg (.alu32 .add d (.imm n))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem xor32 {d a : Reg} (k : W code Q v c (set g d (((g d).setWidth 32 ^^^ (g a).setWidth 32).setWidth 64)) m) : W code Q v (.i (.vg (.alu32 .xor d (.reg a))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem rol {d : Reg} {n : Nat} (h : 1 ≤ n ∧ n ≤ 31) (k : W code Q v c (set g d ((((g d).setWidth 32).rotateLeft n).setWidth 64)) m) :
    W code Q v (.i (.vg (.shift32 .rol d n)) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i (ite_eq_left h) (k _ ⟨rfl, rfl, r, w⟩)
theorem shr {d : Reg} {n : Nat} (h : 1 ≤ n ∧ n ≤ 31) (k : W code Q v c (set g d ((((g d).setWidth 32) >>> n).setWidth 64)) m) :
    W code Q v (.i (.vg (.shift32 .shr d n)) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i (ite_eq_left h) (k _ ⟨rfl, rfl, r, w⟩)
theorem add {d a : Reg} (k : W code Q v c (set g d (g d + g a)) m) : W code Q v (.i (.vg (.alu .add d (.reg a))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem addi {d : Reg} {n : BitVec 32} (k : W code Q v c (set g d (g d + n.signExtend 64)) m) : W code Q v (.i (.vg (.alu .add d (.imm n))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem subi {d : Reg} {n : BitVec 32} (k : W code Q v c (set g d (g d - n.signExtend 64)) m) : W code Q v (.i (.vg (.alu .sub d (.imm n))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem andi {d : Reg} {n : BitVec 32} (k : W code Q v c (set g d (g d &&& n.signExtend 64)) m) : W code Q v (.i (.vg (.alu .and d (.imm n))) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem inc {d : Reg} (k : W code Q v c (set g d (g d + 1)) m) : W code Q v (.i (.vg (.inc d)) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)
theorem dec {d : Reg} (k : W code Q v c (set g d (g d - 1)) m) : W code Q v (.i (.vg (.dec d)) :: c) g m :=
  fun _ ⟨rfl, rfl, r, w⟩ => .i rfl (k _ ⟨rfl, rfl, r, w⟩)

/-! ### A comparison and its jump -/
theorem cmp_b {a b : Reg} {l : L} (t : (g a).toNat < (g b).toNat → W code Q v (code l) g m) (e : ¬ (g a).toNat < (g b).toNat → W code Q v c g m) :
    W code Q v (.i (.vg (.alu .cmp a (.reg b))) :: .jcc .b l :: c) g m := fun s ⟨rfl, rfl, r, w⟩ => .i rfl (by
  by_cases x : (s.gpr a).toNat < (s.gpr b).toNat
  · exact .taken (congrArg some (decide_eq_true x)) (t x _ ⟨rfl, rfl, r, w⟩)
  · exact .not (congrArg some (decide_eq_false x)) (e x _ ⟨rfl, rfl, r, w⟩))
theorem cmpi_b {a : Reg} {n : BitVec 32} {l : L} (t : (g a).toNat < (n.signExtend 64).toNat → W code Q v (code l) g m) (e : ¬ (g a).toNat < (n.signExtend 64).toNat → W code Q v c g m) :
    W code Q v (.i (.vg (.alu .cmp a (.imm n))) :: .jcc .b l :: c) g m := fun s ⟨rfl, rfl, r, w⟩ => .i rfl (by
  by_cases x : (s.gpr a).toNat < (n.signExtend 64).toNat
  · exact .taken (congrArg some (decide_eq_true x)) (t x _ ⟨rfl, rfl, r, w⟩)
  · exact .not (congrArg some (decide_eq_false x)) (e x _ ⟨rfl, rfl, r, w⟩))
theorem test_e {a : Reg} {l : L} (t : g a = 0 → W code Q v (code l) g m) (e : g a ≠ 0 → W code Q v c g m) :
    W code Q v (.i (.vg (.alu .test a (.reg a))) :: .jcc .e l :: c) g m := fun s ⟨rfl, rfl, r, w⟩ => .i rfl (by
  by_cases x : s.gpr a = 0
  · exact .taken (congrArg some (by show (s.gpr a &&& s.gpr a == 0) = true; rw [x]; rfl)) (t x _ ⟨rfl, rfl, r, w⟩)
  · exact .not (congrArg some (by show (s.gpr a &&& s.gpr a == 0) = false; rw [BitVec.and_self]; exact beq_false_of_ne x)) (e x _ ⟨rfl, rfl, r, w⟩))
theorem andi_e {d : Reg} {n : BitVec 32} {l : L} (t : g d &&& n.signExtend 64 = 0 → W code Q v (code l) (set g d (g d &&& n.signExtend 64)) m)
    (e : g d &&& n.signExtend 64 ≠ 0 → W code Q v c (set g d (g d &&& n.signExtend 64)) m) :
    W code Q v (.i (.vg (.alu .and d (.imm n))) :: .jcc .e l :: c) g m := fun s ⟨rfl, rfl, r, w⟩ => .i rfl (by
  by_cases x : s.gpr d &&& n.signExtend 64 = 0
  · exact .taken (congrArg some (beq_iff_eq.2 x)) (t x _ ⟨rfl, rfl, r, w⟩)
  · exact .not (congrArg some (beq_false_of_ne x)) (e x _ ⟨rfl, rfl, r, w⟩))

/-! ### A stripe, and the loop over them -/
def lanesOf (g : G) : Lanes := ⟨(g .rdx).setWidth 32, (g .r8).setWidth 32, (g .r9).setWidth 32, (g .r10).setWidth 32⟩
/-- The registers that a stripe leaves as they were. -/
def Same (g g' : G) : Prop := ∀ r ∈ [Reg.rax, .rbx, .rcx, .rsi, .rsp, .rbp], g' r = g r

theorem round_run {p : Reg} (hp : p = .rsi ∨ p = .rbx) (h : Rd (v.rd ++ v.wr) (g p) 16)
    (k : ∀ g', Same g g' → lanesOf g' = step m (g p) (lanesOf g) → W code Q v c g' m) : W code Q v (round p ++ c) g m := by
  have h0 := h 0 4 (by omega); have h4 := h 4 4 (by omega); have h8 := h 8 4 (by omega); have h12 := h 12 4 (by omega)
  rcases hp with rfl | rfl
  all_goals
    refine ld32 h0 <| imul3w <| add32 <| rol (by decide) <| ld32 h4 <| imul3w <| add32 <| rol (by decide) <|
      ld32 h8 <| imul3w <| add32 <| rol (by decide) <| ld32 h12 <| imul3w <| add32 <| rol (by decide) <|
      imul3w <| imul3w <| imul3w <| imul3w <| k _ ?_ ?_
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [set_at]
    · simp only [lanesOf, step, Fmt.XXH32.round, set_at, reduceCtorEq, ite_true, ite_false, w32, BitVec.add_comm]
      simp

theorem loop_run {e : Reg} (he : e = .rbx ∨ e = .rcx) {l : L} (hl : code l = loop e l c) {n : Nat} : ∀ {g : G}, 16 ≤ n →
    (g .rsi).toNat + n < 2 ^ 48 → g e = g .rsi + BitVec.ofNat 64 (n / 16 * 16) → Rd (v.rd ++ v.wr) (g .rsi) n →
    (∀ g', (∀ r ∈ [Reg.rax, .rbx, .rcx, .rsp, .rbp], g' r = g r) → g' .rsi = g .rsi + BitVec.ofNat 64 (n / 16 * 16) →
      lanesOf g' = lanes m (g .rsi) n (lanesOf g) → W code Q v c g' m) → W code Q v (code l) g m := by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro g h16 lo end_ rd k
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 16 := ⟨n - 16, by omega⟩
  rw [hl]; refine round_run (.inl rfl) (fun k w kw => rd k w (by omega)) fun g' same ln => addi (cmp_b (fun lt => ?_) fun ge => ?_)
  all_goals
    have hs : g' .rsi = g .rsi := same _ (by simp)
    have hE : g' e = g e := by rcases he with rfl | rfl <;> exact same _ (by simp)
    have ne : e ≠ .rsi := by rcases he with rfl | rfl <;> decide
    have s16 : (16 : BitVec 32).signExtend 64 = 16 := by decide
    have dv : (j + 16) / 16 * 16 = j / 16 * 16 + 16 := by omega
  · simp only [set_at, ite_true, ne, ite_false, hs, hE, end_, s16, dv] at lt ⊢
    have : 16 ≤ j := by
      rcases Nat.lt_or_ge j 16 with c | c
      · rw [show j / 16 * 16 = 0 by omega] at lt; bv_omega
      · exact c
    have e1 : set g' .rsi (g .rsi + 16) .rsi = g .rsi + 16 := by simp [set_at]
    have e2 : lanesOf (set g' .rsi (g .rsi + 16)) = step m (g .rsi) (lanesOf g) := by rw [← ln]; simp [lanesOf, set_at]
    refine ih j (by omega) this (by rw [e1]; bv_omega) ?_ (by rw [e1]; exact Rd.add 16 rd) fun g'' s'' r'' l'' => k g'' ?_ ?_ ?_
    · rw [e1, set_at, ite_eq_right ne, hE, end_]; bv_omega
    · intro r hr; rw [s'' r hr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [set_at, reduceCtorEq, ite_false] <;> exact same _ (by simp)
    · rw [r'', e1]; bv_omega
    · rw [l'', e1, e2, lanes_step]
  · simp only [set_at, ite_true, ne, ite_false, hs, hE, end_, s16, dv] at ge ⊢
    have : j < 16 := by
      rcases Nat.lt_or_ge j 16 with c | c
      · exact c
      · exfalso; apply ge; have : 16 ≤ j / 16 * 16 := by omega
        have : j / 16 * 16 ≤ j := by omega
        bv_omega
    refine k _ ?_ ?_ ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [set_at, reduceCtorEq, ite_false] <;> exact same _ (by simp)
    · rw [dv, show j / 16 * 16 = 0 by omega]; simp [set_at]
    · rw [lanes_step, lanes_short this, ← ln]; simp [lanesOf, set_at]
theorem ret (k : ∀ s, Is v g m s → Q s) : W code Q v (.ret :: c) g m := fun s h => .ret (k s h)
end
theorem m16 : (-16 : BitVec 32).signExtend 64 = -16 := by decide
theorem n4 : ((4 : BitVec 32).signExtend 64).toNat = 4 := by decide
theorem n16 : ((16 : BitVec 32).signExtend 64).toNat = 16 := by decide
/-- An argument may be read. -/
theorem arg {v : State} {len : Nat} (h : ⟨(call v).fp 0, len⟩ ∈ v.rd) (l : len < 4096) (k : Nat) (hk : k + 8 ≤ len) :
    InRegions (v.rd ++ v.wr) (v.gpr .rsp + BitVec.ofNat 64 (8 + k)) 8 := by
  have := Rd.of (rs := v.rd ++ v.wr) (List.mem_append_left _ h) (by omega) k 8 hk
  rwa [Call.fp, BitVec.add_assoc, ← BitVec.ofNat_add] at this
theorem len32 (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-! ### `ChecksumZero` -/
section
variable {Q : State → Prop} {v : State} {m : Mem}
theorem tail1_run {n : Nat} : ∀ {g : G}, n < 4 → g .rcx = BitVec.ofNat 64 n → Rd (v.rd ++ v.wr) (g .rsi) n →
    (∀ g', g' .rsp = g .rsp → g' .rbp = g .rbp → (g' .rax).setWidth 32 = tail ((g .rax).setWidth 32) (bytes m (g .rsi) n) → W zero Q v (zero .L_avalanche) g' m) →
    W zero Q v (zero .L_tail1) g m := by
  induction n with
  | zero => intro g _ hn _ k; exact test_e (fun _ => k g rfl rfl rfl) fun h => absurd hn h
  | succ n ih =>
    intro g l hn rd k
    refine test_e (fun h => absurd (hn ▸ h) (by bv_omega)) fun _ => ld8 (rd 0 1 (by omega)) <| imul3w <| add32 <| rol (by decide) <| imul3w <| inc <| dec <| jmp <| ih (by omega) ?_ ?_ ?_
    · simp only [set_at, reduceCtorEq, ite_true, ite_false, hn]; bv_omega
    · simp only [set_at, reduceCtorEq, ite_true, ite_false]; exact Rd.add 1 rd
    · intro g' h1 h2 h3
      simp only [set_at, reduceCtorEq, ite_true, ite_false, w32] at h1 h2 h3
      refine k g' h1 h2 ?_
      rw [h3, tail_1 (by omega)]; simp
theorem tail4_run {n : Nat} : ∀ {g : G}, n < 2 ^ 48 → g .rcx = BitVec.ofNat 64 n → Rd (v.rd ++ v.wr) (g .rsi) n →
    (∀ g', g' .rsp = g .rsp → g' .rbp = g .rbp → (g' .rax).setWidth 32 = tail ((g .rax).setWidth 32) (bytes m (g .rsi) n) → W zero Q v (zero .L_avalanche) g' m) →
    W zero Q v (zero .L_tail4) g m := by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro g l hn rd k
  refine cmpi_b (fun h => ?_) fun h => ?_
  all_goals rw [hn, n4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  · exact tail1_run h hn rd k
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    refine ld32 (rd 0 4 (by omega)) <| imul3w <| add32 <| rol (by decide) <| imul3w <| addi <| subi <| jmp <| ih j (by omega) (by omega) ?_ ?_ ?_
    · simp only [set_at, reduceCtorEq, ite_true, ite_false, hn, show (4 : BitVec 32).signExtend 64 = 4 by decide]; bv_omega
    · simp only [set_at, reduceCtorEq, ite_true, ite_false]; exact Rd.add 4 rd
    · intro g' h1 h2 h3
      simp only [set_at, reduceCtorEq, ite_true, ite_false, w32] at h1 h2 h3
      refine k g' h1 h2 ?_
      rw [h3, tail_4, show (4 : BitVec 32).signExtend 64 = 4 by decide]; simp
end

theorem avalanche_run {v : State} {p : Addr} {n : Nat} (h : Zero.At (call v) p n) {g : G} (sp : g .rsp = v.gpr .rsp) (bp : g .rbp = v.gpr .rbp)
    (e : (avalanche ((g .rax).setWidth 32)).toNat = Fmt.xxh32 (bytes v.mem p n)) :
    W zero (fun t => Zero.Done (call v) (call t) p n) v (zero .L_avalanche) g v.mem := by
  have at32 : g .rsp + BitVec.ofInt 64 32 = (call v).fp 24 := by rw [sp]; rfl
  refine mov32 <| shr (by decide) <| xor32 <| imul3w <| mov32 <| shr (by decide) <| xor32 <| imul3w <| mov32 <| shr (by decide) <| xor32 <| st32 ?_ <| ret ?_
  all_goals simp only [set_at, reduceCtorEq, ite_true, ite_false, w32, at32]
  · rw [show v.wr = _ from h.wr]; exact ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩
  · rintro s ⟨r, mm, _, _⟩
    have sp' : (call s).sp = (call v).sp := by show s.gpr .rsp = v.gpr .rsp; rw [r]; simpa [set_at] using sp
    refine ⟨⟨fun x o _ => ?_, sp', ?_⟩, ?_⟩
    · show s.mem x = v.mem x
      rw [mm, write_at, ite_eq_right]
      have := o _ (h.wr ▸ List.mem_singleton_self _); simp only [Region.Contains] at this; omega
    · show [s.gpr .rbp] = [v.gpr .rbp]; rw [r]; simpa [set_at] using bp
    · show (s.mem.readW ((call s).sp + _) 32).toNat = _
      rw [sp', mm]; rw [← e]; exact congrArg BitVec.toNat (read_same ..)

theorem ChecksumZero_vg : ∀ v p n, Zero.At (call v) p n → Runs cpu zero (fun t => Zero.Done (call v) (call t) p n) (zero .L_entry) v := by
  intro v p n h
  suffices W zero (fun t => Zero.Done (call v) (call t) p n) v (zero .L_entry) v.gpr v.mem from this v ⟨rfl, rfl, rfl, rfl⟩
  have low := h.low
  have rd : Rd (v.rd ++ v.wr) p n := Rd.of (by rw [show v.rd = _ from h.rd]; simp) (by omega)
  have a := arg (v := v) (len := 24) (by rw [show v.rd = _ from h.rd]; simp) (by decide)
  have a0 : v.mem.readW (v.gpr .rsp + BitVec.ofInt 64 8) 64 = p := h.args.1
  have a8 : v.mem.readW (v.gpr .rsp + BitVec.ofInt 64 16) 64 = BitVec.ofNat 64 n := h.args.2
  refine ld (a 0 (by decide)) <| ld (a 8 (by decide)) <| mov32 <| cmpi_b (fun lt => ?_) fun ge => ?_
  all_goals simp only [set_at, reduceCtorEq, ite_true, ite_false, a0, a8] at *
  · rw [n16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at lt
    refine add32i <| jmp <| tail4_run (n := n) (by omega) ?_ ?_ fun g' h1 h2 h3 => avalanche_run h ?_ ?_ ?_
    all_goals simp only [set_at, reduceCtorEq, ite_true, ite_false, w32, len32] at *
    · exact rd
    · exact h1
    · exact h2
    · rw [h3, hash_short lt, BitVec.add_comm p5]
  · rw [n16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ge
    refine mov32i <| mov32i <| xor32 <| mov32i <| mov <| andi <| add <| andi <| jmp <| loop_run (n := n) (.inl rfl) rfl (by omega) ?_ ?_ ?_ fun g' h1 h2 h3 =>
      rol (by decide) <| rol (by decide) <| rol (by decide) <| rol (by decide) <| add32 <| add32 <| add32 <| add32 <| jmp <|
        tail4_run (n := n % 16) (by omega) ?_ ?_ fun g'' h4 h5 h6 => avalanche_run h ?_ ?_ ?_
    all_goals simp only [set_at, reduceCtorEq, ite_true, ite_false, w32, len32, m16, high, show (15 : BitVec 32).signExtend 64 = 15 by decide, low4,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at *
    · exact low
    · exact BitVec.add_comm ..
    · exact rd
    · rw [h1 _ (by simp)]; simp
    · rw [h2]; exact fun k w kw => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact rd _ _ (by omega)
    · rw [h4, h1 _ (by simp)]; simp
    · rw [h5, h1 _ (by simp)]; simp
    · have st : lanes v.mem p n start = lanesOf g' := by rw [h3]; congr 1; simp [lanesOf, set_at, start]
      rw [h6, h2, h1 .rax (by simp), hash_long (by omega), st]
      simp [merge, lanesOf, BitVec.add_comm]

/-! ### `update` -/
section
variable {v : State} {a buf p : Addr} {n : Nat} (h : Update.At (call v) a buf p n) {g : G} (sp : g .rsp = v.gpr .rsp) (bp : g .rbp = v.gpr .rbp) (ha : g .rax = a)
abbrev UQ (v : State) (a buf p : Addr) (n : Nat) (t : State) : Prop := Update.Done (call v) (call t) a buf p n
include h sp bp ha

theorem store_run (e : lanesOf g = let s := bytes v.mem buf (bufLen buf) ++ bytes v.mem p n; (stripes s.length (lanesAt v.mem a) s).1) :
    W update (UQ v a buf p n) v (update .L_store) g v.mem := by
  have wr : v.wr = [⟨a, 16⟩] := h.wr
  have ok (k : Nat) (hk : k + 4 ≤ 16) : InRegions v.wr (g .rax + BitVec.ofNat 64 k) 4 := by rw [ha]; exact Rd.of (by rw [wr]; simp) (by omega) k 4 hk
  refine st32 (ok 0 (by decide)) <| st32 (ok 4 (by decide)) <| st32 (ok 8 (by decide)) <| st32 (ok 12 (by decide)) <| ret ?_
  rintro s ⟨r, mm, _, _⟩
  have mm : s.mem = putLanes v.mem a (lanesOf g) := by rw [mm, ha, show a + BitVec.ofInt 64 0 = a from BitVec.add_zero a]; rfl
  refine ⟨⟨fun x o _ => ?_, ?_, ?_⟩, ?_⟩
  · show s.mem x = v.mem x
    rw [mm]; exact put_other _ _ _ (o _ (h.wr ▸ List.mem_singleton_self _))
  · show s.gpr .rsp = v.gpr .rsp; rw [r, sp]
  · show [s.gpr .rbp] = [v.gpr .rbp]; rw [r, bp]
  · show lanesAt s.mem a = _; rw [mm, lanesAt_put]; exact e

theorem blocks_run (hp : g .rsi = p) (hn : g .rcx = BitVec.ofNat 64 n)
    (e : lanes v.mem p n (lanesOf g) = let s := bytes v.mem buf (bufLen buf) ++ bytes v.mem p n; (stripes s.length (lanesAt v.mem a) s).1) :
    W update (UQ v a buf p n) v (update .L_blocks) g v.mem := by
  have low := h.low
  have rd : Rd (v.rd ++ v.wr) p n := Rd.of (by rw [show v.rd = _ from h.rd]; simp) (by omega)
  refine andi_e (fun z => ?_) fun z => add <| jmp <| loop_run (n := n) (.inr rfl) rfl ?_ ?_ ?_ ?_ fun g' h1 h2 h3 => jmp <| store_run h ?_ ?_ ?_ ?_
  all_goals rw [m16, high, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at z
  · refine store_run h ?_ ?_ ?_ ?_
    · simpa [set_at] using sp
    · simpa [set_at] using bp
    · simpa [set_at] using ha
    · rw [← e, lanes_short (by bv_omega)]; simp [lanesOf, set_at]
  · refine Nat.le_of_not_lt fun l => z ?_; rw [show n / 16 * 16 = 0 by omega]; rfl
  · simpa [set_at, hp] using low
  · simp only [set_at, reduceCtorEq, ite_true, ite_false, m16, high, hn, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; exact BitVec.add_comm ..
  · simpa [set_at, hp] using rd
  · rw [h1 _ (by simp)]; simpa [set_at] using sp
  · rw [h1 _ (by simp)]; simpa [set_at] using bp
  · rw [h1 _ (by simp)]; simpa [set_at] using ha
  · rw [h3, ← e, ← hp]; simp [lanesOf, set_at]
end

theorem update_vg : ∀ v a buf p n, Update.At (call v) a buf p n → Runs cpu update (fun t => Update.Done (call v) (call t) a buf p n) (update .L_entry) v := by
  intro v a buf p n h
  suffices W update (UQ v a buf p n) v (update .L_entry) v.gpr v.mem from this v ⟨rfl, rfl, rfl, rfl⟩
  have i := arg (v := v) (len := 32) (by rw [show v.rd = _ from h.rd]; simp) (by decide)
  have a0 : v.mem.readW (v.gpr .rsp + BitVec.ofInt 64 8) 64 = a := h.args.1
  have a8 : v.mem.readW (v.gpr .rsp + BitVec.ofInt 64 16) 64 = buf := h.args.2.1
  have a16 : v.mem.readW (v.gpr .rsp + BitVec.ofInt 64 24) 64 = p := h.args.2.2.1
  have a24 : v.mem.readW (v.gpr .rsp + BitVec.ofInt 64 32) 64 = BitVec.ofNat 64 n := h.args.2.2.2
  have ra : Rd (v.rd ++ v.wr) a 16 := Rd.of (by rw [show v.wr = _ from h.wr]; simp) (by omega)
  refine ld (i 0 (by decide)) <| ld (i 8 (by decide)) <| ld (i 16 (by decide)) <| ld (i 24 (by decide)) ?_
  simp only [set_at, reduceCtorEq, ite_false, a0, a8, a16, a24]
  refine ld32 (ra 0 4 (by decide)) <| ld32 (ra 4 4 (by decide)) <| ld32 (ra 8 4 (by decide)) <| ld32 (ra 12 4 (by decide)) <| test_e (fun z => ?_) fun nz => ?_
  · have z : buf = 0 := z
    refine blocks_run h rfl rfl rfl rfl rfl ?_
    rw [show bufLen buf = 0 by rw [z]; rfl]; dsimp only; rw [update_nil]; congr 1
    simp only [lanesOf, set_at, reduceCtorEq, ite_true, ite_false, w32]; rw [show a + BitVec.ofInt 64 0 = a from BitVec.add_zero a]; rfl
  · have nz : buf ≠ 0 := nz
    have b16 : bufLen buf = 16 := ite_eq_right nz
    refine round_run (.inr rfl) (Rd.of (by rw [show v.rd = _ from h.rd, b16]; simp [set_at]) (by omega)) fun g' same ln => jmp <| blocks_run h ?_ ?_ ?_ ?_ ?_ ?_
    · rw [same _ (by simp)]; rfl
    · rw [same _ (by simp)]; rfl
    · rw [same _ (by simp)]; rfl
    · rw [same _ (by simp)]; rfl
    · rw [same _ (by simp)]; rfl
    · rw [b16]; dsimp only; rw [update_buf, ln]; congr 2
      simp only [lanesOf, set_at, reduceCtorEq, ite_true, ite_false, w32]; rw [show a + BitVec.ofInt 64 0 = a from BitVec.add_zero a]; rfl
end Lz4.AMD64.XXH32
