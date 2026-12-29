import Lz4.TCB.AMD64
import Lz4.TCB.ARM64
import Lz4.TCB.Frame
/-! **Trusted**: what the assembly in `internal/xxh32` is given and has to do, on Verified Garbage's machines, unmodified. Neither function
has a frame, so its first instruction and its `RET` have the same SP. FP is 8 above it: amd64 has the return address there, and arm64
leaves a word below the arguments. -/
namespace Lz4
open VG

namespace AMD64.XXH32
open X86_64
abbrev cpu : Cpu State Instr Cond := { exec := exec, cond := eval }
abbrev call (v : State) : Call := ⟨v.mem, v.rd, v.wr, v.gpr .rsp, 8, 0, [], [v.gpr .rbp]⟩
end AMD64.XXH32

namespace ARM64.XXH32
open AArch64
abbrev cpu : Cpu State Instr Cond := { exec := exec, cond := eval }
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
