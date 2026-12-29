import Lz4.TCB.XXH32
/-! The arm64 code of `ChecksumZero` and `update`, written by hand from internal/xxh32/xxh32zero_arm64.s. check/ compares it with the machine
code, so nothing here has to be trusted. -/
namespace Lz4.ARM64.XXH32
open VG.AArch64 Fmt.XXH32

inductive ZLab | L_entry | L_loop16 | L_small | L_tail4 | L_tail1 | L_avalanche
inductive ULab | L_entry | L_blocks | L_loop | L_store
abbrev Ln (L : Type) := Line VI Cond L
variable {L : Type}

/-- `MOVD $x, d` -/
def const (d : Reg) (x : BitVec 32) : List (Ln L) := [.i (.vg (.movz .x d (x.setWidth 16) 0)), .i (.vg (.movk .x d ((x >>> 16).setWidth 16) 1))]
/-- The macro `round16`. -/
def round : List (Ln L) :=
  [.i (.ldpw .x6 .x7 .x0 0), .i (.ldpw .x8 .x9 .x0 8), .i (.vg (.addImm .x .x0 .x0 16)),
  .i (.vg (.madd .w .x2 .x6 .x12 .x2)), .i (.vg (.madd .w .x3 .x7 .x12 .x3)), .i (.vg (.madd .w .x4 .x8 .x12 .x4)), .i (.vg (.madd .w .x5 .x9 .x12 .x5)),
  .i (.vg (.ror .w .x2 .x2 19)), .i (.vg (.ror .w .x3 .x3 19)), .i (.vg (.ror .w .x4 .x4 19)), .i (.vg (.ror .w .x5 .x5 19)),
  .i (.vg (.mul .w .x2 .x2 .x11)), .i (.vg (.mul .w .x3 .x3 .x11)), .i (.vg (.mul .w .x4 .x4 .x11)), .i (.vg (.mul .w .x5 .x5 .x11))]
/-- A loop at `l` over the stripes up to R10, and what follows it. -/
def loop (l : L) (c : List (Ln L)) : List (Ln L) := round ++ .i (.vg (.cmp .x0 .x10)) :: .jcc .lo l :: c

/-- `EORW h>>n, h, h` -/
def xorshift (n : Nat) : Ln L := .i (.vg (.logicShift .eor .lsr .w .x2 .x2 .x2 n))

def zero : ZLab → List (Ln ZLab)
  | .L_entry => [.i (.vg (.ldrSp .x0 8)), .i (.vg (.ldrSp .x1 16))] ++
      const .x11 p1 ++ const .x12 p2 ++ const .x13 p3 ++ const .x14 p4 ++ const .x15 p5 ++
      [.i (.vg (.mov .x16 .x1)), .i (.vg (.cmpImm .x1 16)), .jcc .lt .L_small] ++
      const .x2 (p1 + p2) ++ const .x3 p2 ++ .i (.vg (.movZr .x4)) :: const .x5 (0 - p1) ++
      [.i (.vg (.andImm .x6 .x1 1 60 59)), .i (.vg (.add .x .x10 .x0 .x6)), .i (.vg (.andImm .x1 .x1 1 0 3)), .jmp .L_loop16]
  | .L_loop16 => loop .L_loop16
      [.i (.vg (.ror .w .x2 .x2 31)), .i (.vg (.ror .w .x3 .x3 25)), .i (.vg (.ror .w .x4 .x4 20)), .i (.vg (.ror .w .x5 .x5 14)),
      .i (.vg (.add .w .x2 .x2 .x3)), .i (.vg (.add .w .x2 .x2 .x4)), .i (.vg (.add .w .x2 .x2 .x5)), .i (.vg (.add .w .x2 .x2 .x16)), .jmp .L_tail4]
  | .L_small => [.i (.vg (.add .w .x2 .x16 .x15)), .jmp .L_tail4]
  | .L_tail4 => [.i (.vg (.cmpImm .x1 4)), .jcc .lt .L_tail1,
      .i (.vg (.ldrPost .w .x6 .x0 4)), .i (.vg (.madd .w .x2 .x6 .x13 .x2)), .i (.vg (.ror .w .x2 .x2 15)), .i (.vg (.mul .w .x2 .x2 .x14)),
      .i (.vg (.subImm .x .x1 .x1 4)), .jmp .L_tail4]
  | .L_tail1 => [.jcc (.zero .x .x1) .L_avalanche,
      .i (.vg (.ldrPost .b .x6 .x0 1)), .i (.vg (.madd .w .x2 .x6 .x15 .x2)), .i (.vg (.ror .w .x2 .x2 21)), .i (.vg (.mul .w .x2 .x2 .x11)),
      .i (.vg (.subImm .x .x1 .x1 1)), .jmp .L_tail1]
  | .L_avalanche => [xorshift 15, .i (.vg (.mul .w .x2 .x2 .x12)), xorshift 13, .i (.vg (.mul .w .x2 .x2 .x13)), xorshift 16, .i (.strwSp .x2 32), .ret]

def update : ULab → List (Ln ULab)
  | .L_entry => [.i (.vg (.ldrSp .x6 8)), .i (.vg (.ldrSp .x17 16)), .i (.vg (.ldrSp .x0 24)), .i (.vg (.ldrSp .x1 32))] ++ const .x11 p1 ++ const .x12 p2 ++
      [.i (.ldpw .x2 .x3 .x6 0), .i (.ldpw .x4 .x5 .x6 8), .jcc (.zero .x .x17) .L_blocks, .i (.vg (.mov .x16 .x0)), .i (.vg (.mov .x0 .x17))] ++
      round ++ [.i (.vg (.mov .x0 .x16)), .jmp .L_blocks]
  | .L_blocks => [.i (.vg (.andImm .x6 .x1 1 60 59)), .i (.vg (.add .x .x10 .x0 .x6)), .i (.vg (.cmp .x0 .x10)), .jcc .hs .L_store, .jmp .L_loop]
  | .L_loop => loop .L_loop [.jmp .L_store]
  | .L_store => [.i (.vg (.ldrSp .x6 8)), .i (.stpw .x2 .x3 .x6 0), .i (.stpw .x4 .x5 .x6 8), .ret]
end Lz4.ARM64.XXH32
