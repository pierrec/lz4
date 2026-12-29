import Lz4.TCB.XXH32
/-! The amd64 code of `ChecksumZero` and `update`, written by hand from internal/xxh32/xxh32zero_amd64.s. check/ compares it with the machine
code, so nothing here has to be trusted. -/
namespace Lz4.AMD64.XXH32
open VG.X86_64 Fmt.XXH32

inductive ZLab | L_entry | L_loop16 | L_small | L_tail4 | L_tail1 | L_avalanche
inductive ULab | L_entry | L_blocks | L_loop | L_store
abbrev Ln (L : Type) := Line Instr Cond L
variable {L : Type}
/-- `off(b)` -/
abbrev at_ (b : Reg) (off : Int) : MemOp := ⟨b, none, 1, off⟩

/-- `MOVL off(p), x; IMUL3L prime2, x, x; ADDL v, x; ROLL $13, x` -/
def lane (p : Reg) (off : Int) (x v : Reg) : List (Ln L) :=
  [.i (.mov32 x (.mem (at_ p off))), .i (.imul32Imm x x p2), .i (.alu32 .add x (.reg v)), .i (.shift32 .rol x 13)]
/-- The macro `ROUND`. -/
def round (p : Reg) : List (Ln L) :=
  lane p 0 .r11 .rdx ++ lane p 4 .r12 .r8 ++ lane p 8 .r13 .r9 ++ lane p 12 .r14 .r10 ++
  [.i (.imul32Imm .rdx .r11 p1), .i (.imul32Imm .r8 .r12 p1), .i (.imul32Imm .r9 .r13 p1), .i (.imul32Imm .r10 .r14 p1)]
/-- A loop at `l` over the stripes up to `e`, and what follows it. -/
def loop (e : Reg) (l : L) (c : List (Ln L)) : List (Ln L) :=
  round .rsi ++ .i (.alu .add .rsi (.imm 16)) :: .i (.alu .cmp .rsi (.reg e)) :: .jcc .b l :: c

/-- `MOVL AX, R11; SHRL $n, R11; XORL R11, AX` -/
def xorshift (n : Nat) : List (Ln L) := [.i (.mov32 .r11 (.reg .rax)), .i (.shift32 .shr .r11 n), .i (.alu32 .xor .rax (.reg .r11))]

def zero : ZLab → List (Ln ZLab)
  | .L_entry => [.i (.mov .rsi (.mem (at_ .rsp 8))), .i (.mov .rcx (.mem (at_ .rsp 16))), .i (.mov32 .rax (.reg .rcx)),
      .i (.alu .cmp .rcx (.imm 16)), .jcc .b .L_small,
      .i (.mov32 .rdx (.imm (p1 + p2))), .i (.mov32 .r8 (.imm p2)), .i (.alu32 .xor .r9 (.reg .r9)), .i (.mov32 .r10 (.imm (0 - p1))),
      .i (.mov .rbx (.reg .rcx)), .i (.alu .and .rbx (.imm (-16))), .i (.alu .add .rbx (.reg .rsi)), .i (.alu .and .rcx (.imm 15)),
      .jmp .L_loop16]
  | .L_loop16 => loop .rbx .L_loop16
      [.i (.shift32 .rol .rdx 1), .i (.shift32 .rol .r8 7), .i (.shift32 .rol .r9 12), .i (.shift32 .rol .r10 18),
      .i (.alu32 .add .rdx (.reg .r8)), .i (.alu32 .add .rdx (.reg .r9)), .i (.alu32 .add .rdx (.reg .r10)),
      .i (.alu32 .add .rax (.reg .rdx)), .jmp .L_tail4]
  | .L_small => [.i (.alu32 .add .rax (.imm p5)), .jmp .L_tail4]
  | .L_tail4 => [.i (.alu .cmp .rcx (.imm 4)), .jcc .b .L_tail1,
      .i (.mov32 .r11 (.mem (at_ .rsi 0))), .i (.imul32Imm .r11 .r11 p3), .i (.alu32 .add .rax (.reg .r11)), .i (.shift32 .rol .rax 17),
      .i (.imul32Imm .rax .rax p4), .i (.alu .add .rsi (.imm 4)), .i (.alu .sub .rcx (.imm 4)), .jmp .L_tail4]
  | .L_tail1 => [.i (.alu .test .rcx (.reg .rcx)), .jcc .e .L_avalanche,
      .i (.movzx8 .r11 (at_ .rsi 0)), .i (.imul32Imm .r11 .r11 p5), .i (.alu32 .add .rax (.reg .r11)), .i (.shift32 .rol .rax 11),
      .i (.imul32Imm .rax .rax p1), .i (.inc .rsi), .i (.dec .rcx), .jmp .L_tail1]
  | .L_avalanche => xorshift 15 ++ .i (.imul32Imm .rax .rax p2) :: xorshift 13 ++ .i (.imul32Imm .rax .rax p3) :: xorshift 16 ++
      [.i (.store32 (at_ .rsp 32) .rax), .ret]

def update : ULab → List (Ln ULab)
  | .L_entry => [.i (.mov .rax (.mem (at_ .rsp 8))), .i (.mov .rbx (.mem (at_ .rsp 16))), .i (.mov .rsi (.mem (at_ .rsp 24))),
      .i (.mov .rcx (.mem (at_ .rsp 32))),
      .i (.mov32 .rdx (.mem (at_ .rax 0))), .i (.mov32 .r8 (.mem (at_ .rax 4))), .i (.mov32 .r9 (.mem (at_ .rax 8))),
      .i (.mov32 .r10 (.mem (at_ .rax 12))),
      .i (.alu .test .rbx (.reg .rbx)), .jcc .e .L_blocks] ++ round .rbx ++ [.jmp .L_blocks]
  | .L_blocks => [.i (.alu .and .rcx (.imm (-16))), .jcc .e .L_store, .i (.alu .add .rcx (.reg .rsi)), .jmp .L_loop]
  | .L_loop => loop .rcx .L_loop [.jmp .L_store]
  | .L_store => [.i (.store32 (at_ .rax 0) .rdx), .i (.store32 (at_ .rax 4) .r8), .i (.store32 (at_ .rax 8) .r9),
      .i (.store32 (at_ .rax 12) .r10), .ret]
end Lz4.AMD64.XXH32
