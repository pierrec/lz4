import Lz4.TCB.AMD64
import Lz4.TCB.ARM64
import Lz4.TCB.Frame
/-! **Trusted**: what the assembly in `internal/xxh32` is given and has to do, and the instructions there that Verified Garbage does not have.
Neither function has a frame, so its first instruction and its `RET` have the same SP. FP is 8 above it: amd64 has the return address there,
and arm64 leaves a word below the arguments. -/
namespace Lz4
open VG

namespace AMD64.XXH32
open X86_64
/-- Verified Garbage's instructions, and the one it lacks. -/
inductive VI
  | vg (i : Instr)
  /-- `IMUL r32, r32, imm32`: Verified Garbage's `imul32`, with the second factor in the instruction and a destination of its own. -/
  | imul3w (d a : Reg) (n : BitVec 32)
def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .imul3w d a n, s =>
    let t := ((s.gpr a).setWidth 32).toInt * n.toInt
    let r : BitVec 32 := BitVec.ofInt 32 t
    let o := r.toInt != t
    some ((s.setFlags (some o) (some o) none none).setReg32 d r)
abbrev cpu : Cpu State VI Cond := { exec := vexec, cond := eval }
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.gpr .rsp, 8, 0, [], [v.gpr .rbp]⟩
end AMD64.XXH32

namespace ARM64.XXH32
open AArch64
/-- Verified Garbage's instructions, and the three it lacks. -/
inductive VI
  | vg (i : Instr)
  /-- `LDP w1, w2, [n, #off]` and `STP w1, w2, [n, #off]`: Verified Garbage's `ldp` and `stp`, with 32-bit registers. -/
  | ldpw (t1 t2 n : Reg) (off : Nat)
  | stpw (t1 t2 n : Reg) (off : Nat)
  /-- `STR w, [sp, #off]`: Verified Garbage's `strSp`, with a 32-bit register. -/
  | strwSp (t : Reg) (off : Nat)
def vexec : VI → State → Option State
  | .vg i, s => exec i s
  | .ldpw t1 t2 n off, s =>
    if t1 ≠ t2 ∧ off % 4 = 0 ∧ off ≤ 252 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.load a 4).bind fun x => (s.load (a + 4) 4).map fun y => (s.write .w t1 (x.setWidth 32)).write .w t2 (y.setWidth 32)
    else none
  | .stpw t1 t2 n off, s =>
    if off % 4 = 0 ∧ off ≤ 252 then
      let a := s.gpr n + BitVec.ofNat 64 off
      (s.store a 4 ((s.read .w t1).setWidth 32)).bind fun s' => s'.store (a + 4) 4 ((s.read .w t2).setWidth 32)
    else none
  | .strwSp t off, s => if off % 4 = 0 ∧ off < 16384 then s.store (s.sp + BitVec.ofNat 64 off) 4 ((s.read .w t).setWidth 32) else none
abbrev cpu : Cpu State VI Cond := { exec := vexec, cond := eval }
/-- `RET` goes to R30, which the code has to keep too. -/
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.sp, 8, 0, [], [v.gpr .x28, v.gpr .x29, v.gpr .x30]⟩
end ARM64.XXH32

namespace XXH32
/-! ### `ChecksumZero(input []byte) uint32` -/
structure Zero.At (v : Call) (p : Addr) (n : Nat) : Prop where
  rd : v.rd = [⟨p, n⟩, ⟨v.fp 0, 24⟩]
  wr : v.wr = [⟨v.fp 24, 4⟩]
  args : v.word 0 = p ∧ v.word 8 = BitVec.ofNat 64 n
  /-- User addresses. -/
  low : p.toNat + n < 2 ^ 48
structure Zero.Done (v t : Call) (p : Addr) (n : Nat) : Prop where
  keeps : v.Keeps 0 t
  ret : (t.mem.readW (t.fp 24) 32).toNat = Fmt.xxh32 (bytes v.mem p n)

/-! ### `update(v *[4]uint32, buf *[16]byte, input []byte)` -/
/-- `v` in memory. -/
def lanesAt (m : Mem) (v : Addr) : Fmt.XXH32.Lanes := ⟨m.readW v 32, m.readW (v + 4) 32, m.readW (v + 8) 32, m.readW (v + 12) 32⟩
/-- `buf` may be nil, and then has no memory. -/
def bufLen (buf : Addr) : Nat := if buf = 0 then 0 else 16
structure Update.At (c : Call) (v buf p : Addr) (n : Nat) : Prop where
  rd : c.rd = [⟨p, n⟩, ⟨buf, bufLen buf⟩, ⟨c.fp 0, 32⟩]
  wr : c.wr = [⟨v, 16⟩]
  args : c.word 0 = v ∧ c.word 8 = buf ∧ c.word 16 = p ∧ c.word 24 = BitVec.ofNat 64 n
  /-- User addresses. -/
  low : p.toNat + n < 2 ^ 48
/-- `v` is what it was after all whole stripes of `buf` and then `input`. -/
structure Update.Done (c t : Call) (v buf p : Addr) (n : Nat) : Prop where
  keeps : c.Keeps 0 t
  ret : lanesAt t.mem v = let s := bytes c.mem buf (bufLen buf) ++ bytes c.mem p n; (Fmt.XXH32.stripes s.length (lanesAt c.mem v) s).1
end XXH32
end Lz4
