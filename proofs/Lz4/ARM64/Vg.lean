import Lz4.Link
import VerifiedGarbage.TCB.AArch64.Isa
/-! The machine's steps in Verified Garbage's arm64 instructions, for any function: its `State`, `exec` and `CondCode.holds`,
unmodified. **Trusted** here: each `call`, and `Decode.cpu`. check/ compares the instructions that `trans` gives with the machine
code. `R` says which register each number is in. R15 and R16 are scratch registers. -/
namespace Lz4.ARM64
open VG VG.AArch64
variable {A : Type}

abbrev cpu : Cpu State Instr CondCode := { exec := exec, cond := fun c s => some (c.holds s) }
def vreg : V → VReg | .x0 => .v0 | .x1 => .v1 | .x2 => .v2 | .x3 => .v3
def cc : CC → CondCode
  | .e => .eq | .ne => .ne | .b => .lo | .ae => .hs | .a => .hi | .be => .ls | .l => .lt | .ge => .ge | .g => .gt | .le => .le

/-- The fields N, immr and imms of a bitmask immediate, for those that the functions have. -/
def bitmasks : List (Nat × Nat × Nat × Nat) := [(1, 1, 0, 0), (2, 1, 63, 0), (3, 1, 0, 1), (4, 1, 62, 0), (8, 1, 61, 0), (15, 1, 0, 3),
  (32, 1, 59, 0), (64, 1, 58, 0), (240, 1, 60, 3), (255, 1, 0, 7), (65535, 1, 0, 15), (18446744073709551608, 1, 61, 60),
  (0x0101010101010101, 0, 0, 48), (0x0001000100010001, 0, 0, 32)]
def bitmask (n : Nat) (i : Nat → Nat → Nat → Instr) : Option (List Instr) := (bitmasks.lookup n).map fun (a, b, c) => [i a b c]
/-- `MOVD $n, d` -/
def movI (d : Reg) (n : Nat) : Option (List Instr) :=
  if n = 0 then some [.movZr d] else if n = 18446744073709551615 then some [.movn .x d 0 0]
  else if n = 2654435761 then some [.movz .x d 31153 0, .movk .x d 40503 1]
  else if n = 14923729446515703808 then some [.movz .x d 49051 1, .movk .x d 48348 2, .movk .x d 53019 3]
  else bitmask n (.movBitmask d)
/-- `#n`, or `#m, LSL #12`. -/
def imm (n : Nat) (i j : Nat → Instr) : Option (List Instr) :=
  if n < 4096 then some [i n] else if n % 4096 = 0 ∧ n / 4096 < 4096 then some [j (n / 4096)] else none

/-! Loads and stores -/
def msize : Nat → Option MemSize | 1 => some .b | 2 => some .h | 4 => some .w | 8 => some .x | _ => none
/-- `d` in units of `w` bytes, or else in 9 bits. -/
def offs (w : Nat) (d : Int) (i : Nat → Instr) (j : BitVec 9 → Instr) : Option Instr :=
  if 0 ≤ d ∧ d % w = 0 ∧ d < 4096 * w then some (i d.toNat) else if -256 ≤ d ∧ d < 256 then some (j (BitVec.ofInt 9 d)) else none
/-- `d` for a pair of vectors. -/
def poff (d : Int) (i : Nat → Instr) : Option Instr := if 0 ≤ d ∧ d % 16 = 0 ∧ d ≤ 1008 then some (i d.toNat) else none
/-- `k(RSP)` -/
def spAt (k : Nat) (i : Nat → Instr) : Option (List Instr) := if k % 8 = 0 ∧ k < 32768 then some [i k] else none
/-- An access at `a`: `i b d` is that at `d(b)`, and `j b x` at `(b)(x)`. R15 takes the sum of `b` and `x` if both do not do. -/
def at_ (R : N → Option Reg) (a : Ea) (i : Reg → Int → Option Instr) (j : Reg → Reg → Option Instr) : Option (List Instr) :=
  (R a.b).bind fun b => match a.x with
    | none => (i b a.d).map ([·])
    | some x => (R x).bind fun x => match j b x, decide (a.d = 0) with
      | some k, true => some [k]
      | _, _ => (i .x15 a.d).map fun k => [.add .x .x15 b x, k]
def ldI : MemSize → Reg → Reg → Nat → Instr | .b => .ldrb | .h => .ldrh | .w => .ldr .w | .x => .ldr .x
def stI : MemSize → Reg → Reg → Nat → Instr | .b => .strb | .h => .strh | .w => .str .w | .x => .str .x
def ld (R : N → Option Reg) (w : Nat) (t : Reg) (a : Ea) : Option (List Instr) :=
  (msize w).bind fun z => at_ R a (fun b d => offs w d (ldI z t b) (.ldur z t b)) fun b x => some (.ldrR z t b x false)
def st (R : N → Option Reg) (w : Nat) (t : Reg) (a : Ea) : Option (List Instr) :=
  (msize w).bind fun z => at_ R a (fun b d => offs w d (stI z t b) (.stur z t b)) fun b x => some (.strR z t b x false)

section
variable (R : N → Option Reg)
def two (d a : N) (i : Reg → Reg → List Instr) : Option (List Instr) := (R d).bind fun d => (R a).map fun a => i d a
def three (d a b : N) (i : Reg → Reg → Reg → List Instr) : Option (List Instr) := (R d).bind fun d => two R a b (i d)
/-- `r` if the second source is a register, and else `i` or `j`. -/
def bin (d a : N) (s : Opd) (r : Reg → Reg → Reg → Instr) (i j : Reg → Reg → Nat → Instr) : Option (List Instr) := match s with
  | .r b => three R d a b fun d a b => [r d a b]
  | .i n => (R d).bind fun d => (R a).bind fun a => imm n (i d a) (j d a)
def bits (d a : N) (n : Nat) (i : Reg → Reg → Nat → Nat → Nat → Instr) : Option (List Instr) :=
  (R d).bind fun d => (R a).bind fun a => bitmask n (i d a)

/-- `size` is that of an entry of each table. -/
def trans (L : Layout A) (size : Tb → Nat) : Op A → Option (List Instr)
  | .mov d (.i n) => match R d with
    | some d => movI d n
    | none => (movI .x16 n).bind fun i => (L.slot d).bind fun k => (spAt (L.g + k) (.strSp .x16)).map (i ++ ·)
  | .mov d (.r a) => match R d, R a with
    | some d, some a => some [.mov d a]
    | some d, none => (L.slot a).bind fun k => spAt (L.g + k) (.ldrSp d)
    | none, some a => (L.slot d).bind fun k => spAt (L.g + k) (.strSp a)
    | none, none => none
  | .dec d => (R d).map fun d => [.subsImm d d 1]
  | .add d a s => bin R d a s (.add .x) (.addImm .x) (.addImm12 .x)
  | .sub d a s => bin R d a s (.sub .x) (.subImm .x) (.subImm12 .x)
  | .subs d a s => bin R d a s (.subs .x) .subsImm (.subsImm12 .x)
  | .and d a n => bits R d a n .andImm
  | .ands d a n => bits R d a n .andsImm
  | .or d a (.r b) => three R d a b fun d a b => [.logic .orr .x d a b]
  | .or d a (.i n) => bits R d a n .orrImm
  | .mul d a b => three R d a b fun d a b => [.mul .x d a b]
  | .shl d a n => if n < 64 then two R d a fun d a => [.lsl .x d a n] else none
  | .shr d a n => if n < 64 then two R d a fun d a => [.lsr .x d a n] else none
  | .mulw d a b => three R d a b fun d a b => [.mul .w d a b]
  | .shrw d a n => if n < 32 then two R d a fun d a => [.lsr .w d a n] else none
  | .rolw d a n => if 2 ≤ n ∧ n < 32 then two R d a fun d a => [.ror .w d a (32 - n)] else none
  | .uxtw d a => two R d a fun d a => [.mov32 d a]
  | .uxth d a => two R d a fun d a => [.ubfx d a 0 16]
  | .ctz d => (R d).map fun d => [.rbit .x d d, .clz .x d d]
  | .clz d => (R d).map fun d => [.clz .x d d]
  | .cmp a s => bin R a a s (fun _ => .cmp) (fun _ => .cmpImm) (fun _ => .cmpImm12 .x)
  | .cmpw a b => two R a b fun a b => [.cmp32 a b]
  | .cmpm a m => (R a).bind fun a => (ld R 4 .x16 m).map (· ++ [.cmp32 a .x16])
  | .test a => (R a).map fun a => [.tst .x a a]
  | .tst a (.r b) => two R a b fun a b => [.tst .x a b]
  | .tst a (.i n) => (R a).bind fun a => bitmask n (.tstImm a)
  | .csel c d a b => three R d a b fun d a b => [.cselc .x d a b (cc c)]
  | .ld w d a => (R d).bind fun d => ld R w d a
  | .st w a (.r s) => (R s).bind fun s => st R w s a
  | .st w a (.i n) => (movI .x16 n).bind fun i => (st R w .x16 a).map (i ++ ·)
  | .xorm d a => (R d).bind fun d => (ld R 8 .x16 a).map (· ++ [.logic .eor .x d d .x16, .tst .x d d])
  | .ldx d a => at_ R a (fun b k => offs 16 k (.ldrq (vreg d) b) (.ldurq (vreg d) b)) fun _ _ => none
  | .stx a s => at_ R a (fun b k => offs 16 k (.strq (vreg s) b) (.sturq (vreg s) b)) fun _ _ => none
  | .ldx2 d e a => if d ≠ e then at_ R a (fun b k => poff k (.ldpq (vreg d) (vreg e) b)) fun _ _ => none else none
  | .stx2 a s t => at_ R a (fun b k => poff k (.stpq (vreg s) (vreg t) b)) fun _ _ => none
  | .splat s => (R s).map fun s => [.vop (.dup .d2 .v0 s), .vop (.dup .d2 .v1 s), .vop (.dup .d2 .v2 s), .vop (.dup .d2 .v3 s)]
  | .tget k d b h => (msize (size k)).bind fun z => three R d b h fun d b h => [.ldrR z d b h true]
  | .tput k b h s => (msize (size k)).bind fun z => three R s b h fun s b h => [.strR z s b h true]
  | .seen d z w h (some t) => if t ≠ d ∧ t ≠ z ∧ t ≠ w ∧ w ≠ d then
      (R t).bind fun t => (R w).bind fun w => (two R .one h fun o h => [.shiftv .lsl .w t o h, .tst .w t w]).bind fun i =>
        (two R d z fun d z => [.cselc .x d z d .eq, .logic .orr .w w w t]).map (i ++ ·) else none
  | .mark w h (some t) => if t ≠ w then
      (R t).bind fun t => (R w).bind fun w => two R .one h fun o h => [.shiftv .lsl .w t o h, .logic .orr .w w w t] else none
  | .qput b n s => (R s).bind fun s => st R 4 s ⟨b, none, n⟩
  | .arg d a => (R d).bind fun d => spAt (L.g + L.p + L.off a) (.ldrSp d)
  | .res r s => if r.pos + 8 ≤ L.nr then (R s).bind fun s => spAt (L.g + L.p + L.na + r.pos) (.strSp s) else none
  -- amd64's alone.
  | .lea .. | .zero _ | .inc _ | .feat _ | .copy64 .. | .vzeroupper | .prefetchw | .seen _ _ _ _ none | .mark _ _ none => none
end

/-- `v` as `Contract.lean` sees it. FP is 88 above SP: 80 bytes that hold the frame and R30, and the word below the arguments. The
code does not use the frame. -/
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.sp, 88, 8, [], [v.gpr .x28, v.gpr .x29]⟩
/-- The same for `decodeBlock`, whose frame is 128 bytes. It keeps numbers in 104 of them, above R30, which the prologue saved at SP. -/
abbrev Decode.call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.sp, 136, 8, [⟨v.sp + 8, 104⟩], [v.gpr .x28, v.gpr .x29]⟩
/-- The machine that it runs on, which has `runtime·memmove`. -/
abbrev Decode.cpu (S : Nat) : Cpu State Instr CondCode :=
  { ARM64.cpu with callOk := fun s => (Decode.call s).MoveOk, called := fun s t => (Decode.call s).Moved S (Decode.call t) }

/-- `s` describes `v`, in a run that began as `v0`. -/
structure Rel (R : N → Option Reg) (L : Layout A) (E : Env A) (F : Nat) (v0 v : State) (s : St) : Prop where
  g : ∀ n r, R n = some r → (v.gpr r).toNat = s.get n
  x : ∀ x j, j < 16 → s.getx x j = (v.v (vreg x)).extractLsb' (8 * j) 8
  zf : ∀ b, s.zf = some b → v.zf = b
  cf : ∀ b, s.cf = some b → v.c = !b
  lt : ∀ b, s.lt = some b → (v.nf != v.vf) = b
  sp : v.sp.toNat + L.g = F
  k : v.rd = v0.rd ∧ v.wr = v0.wr ∧ v.gpr .x28 = v0.gpr .x28 ∧ v.gpr .x29 = v0.gpr .x29
  mr : Mr L E F (mm v.mem) s
end Lz4.ARM64
