import Lz4.AMD64.Cpu
import Lz4.Link
/-! The machine's steps in x86-64 instructions, for any function. **Trusted** here: each `call`, and `Decode.cpu`. check/ compares the
instructions that `trans` gives with the machine code. -/
namespace Lz4.AMD64
open VG VG.X86_64
variable {A : Type}

/-- The numbers that are in registers. -/
def reg : N → Option Reg
  | .ax => some .rax | .bx => some .rbx | .cx => some .rcx | .dx => some .rdx | .si => some .rsi | .di => some .rdi | .r8 => some .r8
  | .r9 => some .r9 | .r10 => some .r10 | .r11 => some .r11 | .r12 => some .r12 | .r13 => some .r13 | .r14 => some .r14 | _ => none
def xmm : V → XReg | .x0 => .xmm0 | .x1 => .xmm1 | .x2 => .xmm2 | .x3 => .xmm3
def cc : CC → Cond
  | .e => .e | .ne => .ne | .b => .b | .ae => .ae | .a => .a | .be => .be | .l => .l | .ge => .ge | .g => .g | .le => .le

/-- An operand: a register, a slot of the frame, or an immediate that its sign extends to. -/
def opd (L : Layout A) : Opd → Option Src
  | .r a => match reg a with | some r => some (.reg r) | none => (L.slot a).map fun k => .mem (spOp k)
  | .i n => if n < 2147483648 then some (.imm (BitVec.ofNat 32 n)) else if n = 18446744073709551608 then some (.imm 0xfffffff8) else none
/-- `d(b)(x*k)` -/
def memop (b : N) (x : Option N) (k : Nat) (d : Int) : Option MemOp :=
  (reg b).bind fun b => match x with | none => some ⟨b, none, 1, d⟩ | some x => (reg x).map fun x => ⟨b, some x, k, d⟩
abbrev Ea.op (a : Ea) : Option MemOp := memop a.b a.x 1 a.d

/-- Two-operand instructions: the first source is the destination. -/
def alu (L : Layout A) (o : AluOp) (d a : N) (s : Opd) : Option (List VI) :=
  if d = a then (reg d).bind fun d => (opd L s).map fun s => [.vg (.alu o d s)] else none
def shift (i : Reg → Instr) (lim : Nat) (d a : N) (n : Nat) : Option (List VI) :=
  if d = a ∧ 1 ≤ n ∧ n < lim then (reg d).map fun d => [.vg (i d)] else none
def two (d a : N) (i : Reg → Reg → VI) : Option (List VI) := (reg d).bind fun d => (reg a).map fun a => [i d a]

def bts (w n : Reg) : VI := .vg (.bts32 w n)

/-- `size` is that of an entry of each table, and `feat` is what the CPU has. -/
def trans (L : Layout A) (size : Tb → Nat) (feat : Feat → Bool) : Op A → Option (List VI)
  | .mov d (.i n) => match reg d with
    | some d => if n < 4294967296 then some [.vg (.mov32 d (.imm (BitVec.ofNat 32 n)))] else
        if n < 18446744073709551616 then some [.vg (.movImm64 d (BitVec.ofNat 64 n))] else none
    | none => if n < 2147483648 then (L.slot d).map fun k => [.vg (.storeImm (spOp k) (BitVec.ofNat 32 n))] else none
  | .mov d (.r a) => match reg d with
    | some d => (opd L (.r a)).map fun a => [.vg (.mov d a)]
    | none => (L.slot d).bind fun k => (reg a).map fun a => [.vg (.store (spOp k) a)]
  | .lea d a => (reg d).bind fun d => (Ea.op a).map fun a => [.vg (.lea d a)]
  | .zero d => (reg d).map fun d => [.vg (.alu .xor d (.reg d))]
  | .dec d => (reg d).map fun d => [.vg (.dec d)]
  | .inc d => (reg d).map fun d => [.vg (.inc d)]
  | .add d a s => alu L .add d a s
  | .sub d a s | .subs d a s => alu L .sub d a s
  | .and d a n | .ands d a n => alu L .and d a (.i n)
  | .or d a s => alu L .or d a s
  | .mul d a b => if d = a then two d b fun d b => .vg (.imul d b) else none
  | .shl d a n => shift (.shift .shl · n) 64 d a n
  | .shr d a n => shift (.shift .shr · n) 64 d a n
  | .mulw d a b => if d = a then two d b fun d b => .vg (.imul32 d b) else none
  | .shrw d a n => shift (.shift32 .shr · n) 32 d a n
  | .rolw d a n => if 2 ≤ n then shift (.shift32 .rol · n) 32 d a n else none
  | .uxtw d a => two d a fun d a => .vg (.mov32 d (.reg a))
  | .uxth d a => two d a fun d a => .vg (.movzx16rq d a)
  | .ctz d => (reg d).map fun d => [.vg (.bitScan .bsf d d)]
  | .clz d => (reg d).map fun d => [.vg (.bitScan .bsr d d), .vg (.alu .xor d (.imm 63))]
  | .cmp a s => alu L .cmp a a s
  | .cmpw a b => two a b fun a b => .vg (.alu32 .cmp a (.reg b))
  | .cmpm a m => (reg a).bind fun a => (Ea.op m).map fun m => [.vg (.alu32 .cmp a (.mem m))]
  | .test a => (reg a).map fun a => [.vg (.alu .test a (.reg a))]
  | .tst a s => alu L .test a a s
  | .feat f => some [.cmpBool f (feat f)]
  | .csel c d a b => if d = b then two d a fun d a => .vg (.cmov (cc c) d (.reg a)) else none
  | .ld w d a => (reg d).bind fun d => (Ea.op a).bind fun a => match w with
    | 1 => some [.vg (.movzx8 d a)] | 2 => some [.vg (.movzx16 d a)] | 4 => some [.vg (.mov32 d (.mem a))] | 8 => some [.vg (.mov d (.mem a))] | _ => none
  | .st w a (.r s) => (reg s).bind fun s => (Ea.op a).bind fun a => match w with
    | 1 => some [.vg (.store8 a s)] | 2 => some [.vg (.store16 a s)] | 4 => some [.vg (.store32 a s)] | 8 => some [.vg (.store a s)] | _ => none
  | .st w a (.i n) => if w = 1 ∧ n < 256 then (Ea.op a).map fun a => [.vg (.storeImm8 a (BitVec.ofNat 8 n))] else none
  | .xorm d a => (reg d).bind fun d => (Ea.op a).map fun a => [.vg (.alu .xor d (.mem a))]
  | .ldx d a => (Ea.op a).map fun a => [.vg (.movdquLoad (xmm d) a)]
  | .stx a s => (Ea.op a).map fun a => [.vg (.movdquStore a (xmm s))]
  | .splat s => (reg s).map fun s => [.vg (.xop (.movq .xmm0 s)), .vg (.xop (.bin .punpcklqdq .xmm0 .xmm0)), .vg (.xop (.bin .movdqa .xmm1 .xmm0)),
      .vg (.xop (.bin .movdqa .xmm2 .xmm0)), .vg (.xop (.bin .movdqa .xmm3 .xmm0))]
  | .copy64 d s => (reg d).bind fun d => (reg s).map fun s => [.vg (.vmovdquLoad .l256 .xmm0 ⟨s, none, 1, 0⟩), .vg (.vmovdquLoad .l256 .xmm1 ⟨s, none, 1, 32⟩),
      .vg (.vmovdquStore .l256 ⟨d, none, 1, 0⟩ .xmm0), .vg (.vmovdquStore .l256 ⟨d, none, 1, 32⟩ .xmm1)]
  | .vzeroupper => some [.vg (.vop .vzeroupper)]
  | .prefetchw => some [.prefetchw]
  -- arm64's alone.
  | .ldx2 .. | .stx2 .. => none
  | .tget k d b h => (reg d).bind fun d => (memop b (some h) (size k) 0).bind fun a => match size k with
    | 2 => some [.vg (.movzx16 d a)] | 4 => some [.vg (.mov32 d (.mem a))] | _ => none
  | .tput k b h s => (reg s).bind fun s => (memop b (some h) (size k) 0).bind fun a => match size k with
    | 2 => some [.vg (.store16 a s)] | 4 => some [.vg (.store32 a s)] | _ => none
  | .seen d z w h none => if d ≠ w ∧ z ≠ w then (two w h bts).bind fun x => (two d z fun d z => .vg (.cmov .ae d (.reg z))).map (x ++ ·) else none
  | .mark w h none => two w h bts
  | .seen _ _ _ _ (some _) | .mark _ _ (some _) => none
  | .qput b n s => (reg s).bind fun s => (memop b none 1 n).map fun a => [.vg (.store32 a s)]
  | .arg d a => (reg d).map fun d => [.vg (.mov d (.mem (spOp (L.p + L.off a))))]
  | .res r s => if r.pos + 8 ≤ L.nr then (reg s).map fun s => [.vg (.store (spOp (L.p + L.na + r.pos)) s)] else none

/-- `v` as `Contract.lean` sees it, with the 64 bytes of the frame that hold numbers. -/
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.gpr .rsp, 80, 0, [⟨v.gpr .rsp, 64⟩], [v.gpr .rbp]⟩
/-- The same for `decodeBlock`, whose frame holds 104 bytes of them. -/
abbrev Decode.call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.gpr .rsp, 120, 0, [⟨v.gpr .rsp, 104⟩], [v.gpr .rbp]⟩
/-- The machine that it runs on, which has `runtime·memmove`. -/
abbrev Decode.cpu (S : Nat) : Cpu State VI Cond :=
  { AMD64.cpu with callOk := fun s => (Decode.call s).MoveOk, called := fun s t => (Decode.call s).Moved S (Decode.call t) }

/-- `s` describes `v`, in a run that began as `v0`. -/
structure Rel (L : Layout A) (E : Env A) (F : Nat) (v0 v : State) (s : St) : Prop where
  g : ∀ n r, reg n = some r → (v.gpr r).toNat = s.get n
  x : ∀ x j, j < 16 → s.getx x j = (v.xmm (xmm x)).extractLsb' (8 * j) 8
  zf : ∀ b, s.zf = some b → v.zf = some b
  cf : ∀ b, s.cf = some b → v.cf = some b
  lt : ∀ b, s.lt = some b → ∃ f o, v.sf = some f ∧ v.of = some o ∧ (f != o) = b
  sp : (v.gpr .rsp).toNat = F
  k : v.rd = v0.rd ∧ v.wr = v0.wr ∧ v.gpr .rbp = v0.gpr .rbp
  mr : Mr L E F (mm v.mem) s
end Lz4.AMD64
