package main

// encodeAMD64 generates the amd64 assembly fast block compressor
// (compressBlockCore). It implements the exact same algorithm as
// compressBlockCoreGo in block.go and produces bit-for-bit identical output.
//
// Register allocation (BP, R14, and R15 are untouched for frame-pointer and
// -dynlink safety):
//
//	SI   si (current source index)
//	DI   dstPtr (current write pointer in dst)
//	R8   &src[0]
//	R9   sn = len(src) - mfLimit
//	R10  anchor (source index of pending literals; temp srcLit during copy)
//	R11  &table[0]  (*[65536]uint16)
//	R12  &inUse[0]  (*[2048]uint32)
//	R13  prime6bytes (227718039650203)
//	AX, BX, CX, DX  scratch
//	X0..X4  16-byte/32-byte match-extend & literal-copy scratch
//
// Stack frame (32 bytes):
//
//	0(SP)   dstEnd = &dst[0] + len(dst)
//	8(SP)   match (search loop) / offset (match emit)
//	16(SP)  entry1 (search loop) / mBase (match extend)
//	24(SP)  entry2 (search loop) / lLen (match emit)
func encodeAMD64(a *asm) {
	a.I(`
//go:build gc && !noasm && !nounsafe && !purego

#include "textflag.h"

#define MF_LIMIT     14
#define PRIME6BYTES  227718039650203

// func compressBlockCore(dst, src []byte, table *[htSize]uint16, inUse *[htSize/32]uint32) (di, anchor int)
TEXT ·compressBlockCore(SB), NOSPLIT, $32-80
	MOVQ dst_base+0(FP), DI
	MOVQ dst_len+8(FP), AX
	ADDQ DI, AX
	MOVQ AX, 0(SP)               // dstEnd

	MOVQ src_base+24(FP), R8
	MOVQ src_len+32(FP), R9
	SUBQ $MF_LIMIT, R9           // sn = len(src) - mfLimit
	CMPQ R9, $0
	JLE  done_zero

	MOVQ table+48(FP), R11
	MOVQ inUse+56(FP), R12
	MOVQ $PRIME6BYTES, R13

	XORQ SI, SI                  // si = 0
	XORQ R10, R10                // anchor = 0

loop:
	CMPQ SI, R9
	JAE  done

	// Load 8 bytes at src[si] for 3-way hash & match check.
	MOVQ (R8)(SI*1), AX
	MOVQ AX, 8(SP)               // save match

	// h = blockHash(match) -> BX
	MOVQ  AX, BX
	SHLQ  $16, BX
	IMULQ R13, BX
	SHRQ  $48, BX

	// h2 = blockHash(match >> 8) -> CX
	MOVQ  AX, CX
	SHRQ  $8, CX
	SHLQ  $16, CX
	IMULQ R13, CX
	SHRQ  $48, CX

	// Read entry1 = get(h) before any puts (branchless to avoid h1==h2
	// mispredictions on columnar/structured inputs).
	MOVL    BX, DX
	SHRL    $5, DX
	MOVL    (R12)(DX*4), AX
	MOVWLZX (R11)(BX*2), DX
	BTL     BX, AX
	SBBL    AX, AX
	ANDL    AX, DX
	MOVQ    DX, 16(SP)           // save entry1

	// Read entry2 = get(h2) before any puts.
	MOVL    CX, DX
	SHRL    $5, DX
	MOVL    (R12)(DX*4), AX
	MOVWLZX (R11)(CX*2), DX
	BTL     CX, AX
	SBBL    AX, AX
	ANDL    AX, DX
	MOVQ    DX, 24(SP)           // save entry2

	// put(h, si)
	MOVW SI, (R11)(BX*2)
	MOVL BX, DX
	SHRL $5, DX
	MOVL (R12)(DX*4), AX
	BTSL BX, AX
	MOVL AX, (R12)(DX*4)

	// put(h2, si+1)
	LEAL 1(SI), AX
	MOVW AX, (R11)(CX*2)
	MOVL CX, DX
	SHRL $5, DX
	MOVL (R12)(DX*4), AX
	BTSL CX, AX
	MOVL AX, (R12)(DX*4)

	// Check match 1 at si.
	MOVQ    8(SP), AX            // AX = match
	MOVQ    SI, DX
	SUBQ    16(SP), DX
	MOVWLZX DX, DX               // offset1 = uint16(si - entry1)
	TESTQ   DX, DX
	JZ      try_match2
	MOVQ    SI, BX
	SUBQ    DX, BX               // ref1 = si - offset1
	CMPL    AX, (R8)(BX*1)
	JE      match_found

try_match2:
	INCQ    SI                   // si += 1
	SHRQ    $8, AX               // match >> 8
	MOVQ    SI, DX
	SUBQ    24(SP), DX
	MOVWLZX DX, DX               // offset2 = uint16((si+1) - entry2)
	TESTQ   DX, DX
	JZ      try_match3
	MOVQ    SI, BX
	SUBQ    DX, BX               // ref2 = (si+1) - offset2
	CMPL    AX, (R8)(BX*1)
	JE      match_found

try_match3:
	INCQ SI                      // si += 2
	SHRQ $8, AX                  // match >> 16

	// h3 = blockHash(match >> 16) -> BX
	MOVQ  AX, BX
	SHLQ  $16, BX
	IMULQ R13, BX
	SHRQ  $48, BX

	// Combined get(h3) + put(h3, si).
	MOVL    BX, CX
	SHRL    $5, CX               // CX = h3 >> 5
	MOVL    (R12)(CX*4), DX      // DX = inUse[h3>>5]
	BTSL    BX, DX               // CF = old bit; set bit in DX
	MOVL    DX, (R12)(CX*4)      // store updated inUse (preserves CF)
	SBBL    DX, DX               // DX = -1 if old bit set, else 0
	MOVWLZX (R11)(BX*2), CX      // CX = old table[h3]
	MOVW    SI, (R11)(BX*2)      // table[h3] = uint16(si)
	ANDL    DX, CX               // CX = entry3

	MOVQ    SI, DX
	SUBQ    CX, DX
	MOVWLZX DX, DX               // offset3 = uint16((si+2) - entry3)
	TESTQ   DX, DX
	JZ      no_match
	MOVQ    SI, BX
	SUBQ    DX, BX               // ref3 = (si+2) - offset3
	CMPL    AX, (R8)(BX*1)
	JE      match_found

no_match:
	// si += 2 + (si - anchor) >> 7
	MOVQ SI, AX
	SUBQ R10, AX
	SHRQ $7, AX
	LEAQ 2(SI)(AX*1), SI
	JMP  loop

match_found:
	// DX = offset (1..65535), SI = match position.
	// Extend match backwards while si > anchor && si > offset && src[si-1] == src[si-offset-1].
	MOVQ $4, CX                  // mLen = 4
	MOVQ SI, BX
	SUBQ DX, BX                  // BX = si - offset

back_loop:
	CMPQ SI, R10
	JBE  back_done
	TESTQ BX, BX
	JZ   back_done
	MOVB -1(R8)(SI*1), AX
	CMPB AX, -1(R8)(BX*1)
	JNE  back_done
	DECQ SI
	DECQ BX
	INCQ CX
	JMP  back_loop

back_done:
	MOVQ SI, AX
	SUBQ R10, AX                 // lLen = si - anchor
	MOVQ AX, 24(SP)              // save lLen
	LEAQ 4(SI), BX               // mBase = si + minMatch
	MOVQ BX, 16(SP)              // save mBase
	ADDQ CX, SI                  // si += mLen

	// Extend match forwards: fast 8-byte initial probe (optimal for short
	// matches); long matches branch out-of-line to the 32-byte SSE2 loop.
	MOVQ SI, CX
	SUBQ DX, CX                  // CX = si - offset (>= 0)
	MOVQ R9, BX
	SUBQ $8, BX                  // BX = sn - 8 (signed)
	CMPQ SI, BX
	JG   fwd_done
	MOVQ (R8)(SI*1), AX
	XORQ (R8)(CX*1), AX
	JZ   fwd_long

fwd_diff8:
	BSFQ AX, AX
	SHRQ $3, AX
	ADDQ AX, SI

fwd_done:
	// CX = mLen = si - mBase; AX = lLen; DX = offset.
	MOVQ SI, CX
	SUBQ 16(SP), CX              // mLen
	MOVQ 24(SP), AX              // lLen
	MOVQ 0(SP), BX               // dstEnd
	CMPQ DI, BX
	JAE  short_buf

	MOVQ DX, 8(SP)               // save offset

	// tok = min(mLen, 15) in DX.
	MOVQ CX, DX
	CMPQ DX, $15
	JBE  tok_mlen_ok
	MOVQ $15, DX

tok_mlen_ok:
	// Encode token + literal length.
	CMPQ AX, $15
	JAE  lit_len_long
	SHLQ $4, AX
	ORQ  AX, DX
	MOVB DX, (DI)
	INCQ DI
	SHRQ $4, AX                  // restore lLen (< 15) without stack reload

copy_literals:
	// AX = lLen, BX = dstEnd, R10 = anchor, DI = dstPtr.
	TESTQ AX, AX
	JZ    copy_lit_done
	MOVQ  BX, DX
	SUBQ  DI, DX                 // avail = dstEnd - DI
	CMPQ  AX, DX
	JA    short_buf

	CMPQ AX, $16
	JA   copy_lit_big

	// 1 <= lLen <= 16: use a single 16-byte copy if dst has >= 16 bytes
	// and anchor+16 <= len(src) (i.e. anchor+2 <= sn).
	CMPQ DX, $16
	JB   copy_lit_small_tight
	LEAQ 2(R10), DX
	CMPQ DX, R9
	JA   copy_lit_small_tight
	LEAQ  (R8)(R10*1), R10
	MOVOU (R10), X0
	MOVOU X0, (DI)
	ADDQ  AX, DI

copy_lit_done:
	MOVQ SI, R10                 // anchor = si

	// Encode 2-byte little-endian offset.
	MOVQ BX, DX
	SUBQ DI, DX
	CMPQ DX, $2
	JB   short_buf
	MOVQ 8(SP), DX
	MOVW DX, (DI)
	ADDQ $2, DI

	// Encode match length part 2 (if mLen >= 15).
	CMPQ CX, $15
	JAE  mlen_long

mlen_done:
	// Stop if we can no longer load next values.
	CMPQ SI, R9
	JAE  done

	// Hash match end-2: put(blockHash(load64(src, si-2)), si-2).
	MOVQ  -2(R8)(SI*1), AX
	SHLQ  $16, AX
	IMULQ R13, AX
	SHRQ  $48, AX                // AX = h
	LEAQ  -2(SI), DX
	MOVW  DX, (R11)(AX*2)
	MOVL  AX, CX
	SHRL  $5, CX
	MOVL  (R12)(CX*4), DX
	BTSL  AX, DX
	MOVL  DX, (R12)(CX*4)
	JMP   loop

done:
	SUBQ dst_base+0(FP), DI
	MOVQ DI, di+64(FP)
	MOVQ R10, anchor+72(FP)
	RET

done_zero:
	MOVQ $0, di+64(FP)
	MOVQ $0, anchor+72(FP)
	RET

short_buf:
	MOVQ $-1, di+64(FP)
	MOVQ $0, anchor+72(FP)
	RET

// --- Out-of-line cold/long paths (keep hot match loop compact in L1i) ---

fwd_long:
	// First 8 bytes matched. Check a second 8-byte chunk before entering the
	// 32-byte SSE2 loop so 12..19 byte matches (common in JSON/columnar data)
	// stay on the low-latency GPR path.
	ADDQ $8, SI
	ADDQ $8, CX
	CMPQ SI, BX
	JG   fwd_done
	MOVQ (R8)(SI*1), AX
	XORQ (R8)(CX*1), AX
	JNZ  fwd_diff8
	ADDQ $8, SI
	ADDQ $8, CX

	MOVQ R9, BX
	SUBQ $32, BX                 // BX = sn - 32 (signed)
	CMPQ SI, BX
	JG   fwd_loop8_setup

fwd_loop32:
	MOVOU    (R8)(SI*1), X0
	MOVOU    (R8)(CX*1), X1
	PCMPEQB  X1, X0
	MOVOU    16(R8)(SI*1), X2
	MOVOU    16(R8)(CX*1), X3
	PCMPEQB  X3, X2
	MOVO     X0, X4
	PAND     X2, X4
	PMOVMSKB X4, AX
	CMPL     AX, $0xFFFF
	JNE      fwd_diff32
	ADDQ     $32, SI
	ADDQ     $32, CX
	CMPQ     SI, BX
	JLE      fwd_loop32
	JMP      fwd_loop8_setup

fwd_diff32:
	PMOVMSKB X0, AX
	XORL     $0xFFFF, AX
	JNZ      fwd_diff16
	ADDQ     $16, SI
	PMOVMSKB X2, AX
	XORL     $0xFFFF, AX

fwd_diff16:
	BSFL AX, AX
	ADDQ AX, SI
	JMP  fwd_done

fwd_loop8_setup:
	MOVQ R9, BX
	SUBQ $8, BX

fwd_loop8:
	CMPQ SI, BX
	JG   fwd_done
	MOVQ (R8)(SI*1), AX
	XORQ (R8)(CX*1), AX
	JNZ  fwd_diff8
	ADDQ $8, SI
	ADDQ $8, CX
	JMP  fwd_loop8

lit_len_long:
	ORQ  $0xF0, DX
	MOVB DX, (DI)
	INCQ DI
	MOVQ AX, DX
	SUBQ $15, DX                 // l = lLen - 15
	CMPQ DX, $255
	JB   lit_len_last

lit_len_loop:
	CMPQ DI, BX
	JAE  short_buf
	MOVB $0xFF, (DI)
	INCQ DI
	SUBQ $255, DX
	CMPQ DX, $255
	JAE  lit_len_loop

lit_len_last:
	CMPQ DI, BX
	JAE  short_buf
	MOVB DX, (DI)
	INCQ DI
	JMP  copy_literals

copy_lit_big:
	LEAQ (R8)(R10*1), R10
	// lLen > 16. Fast path for 17..32 bytes: two overlapping 16-byte copies.
	CMPQ AX, $32
	JA   copy_lit_gt32
	MOVOU (R10), X0
	MOVOU -16(R10)(AX*1), X1
	MOVOU X0, (DI)
	MOVOU X1, -16(DI)(AX*1)
	ADDQ  AX, DI
	JMP   copy_lit_done

copy_lit_gt32:
	MOVQ AX, DX                  // remaining = lLen

copy_lit_loop32:
	MOVOU (R10), X0
	MOVOU 16(R10), X1
	MOVOU X0, (DI)
	MOVOU X1, 16(DI)
	ADDQ  $32, R10
	ADDQ  $32, DI
	SUBQ  $32, DX
	CMPQ  DX, $32
	JA    copy_lit_loop32

	CMPQ DX, $16
	JBE  copy_lit_tail16
	MOVOU (R10), X0
	MOVOU X0, (DI)
	ADDQ  $16, R10
	ADDQ  $16, DI
	SUBQ  $16, DX

copy_lit_tail16:
	// Overlapping copy of the final 16 bytes (1 <= DX <= 16).
	MOVOU -16(R10)(DX*1), X0
	MOVOU X0, -16(DI)(DX*1)
	ADDQ  DX, DI
	JMP   copy_lit_done

copy_lit_small_tight:
	LEAQ (R8)(R10*1), R10

copy_lit_byte_loop:
	MOVB (R10), DX
	MOVB DX, (DI)
	INCQ R10
	INCQ DI
	DECQ AX
	JNZ  copy_lit_byte_loop
	JMP  copy_lit_done

mlen_long:
	SUBQ $15, CX
	CMPQ CX, $255
	JB   mlen_last

	// Fast path for very long matches: write 8x 0xFF at a time while CX >= 2040.
	CMPQ CX, $2040
	JB   mlen_loop
	MOVQ BX, DX
	SUBQ DI, DX                  // avail = dstEnd - DI
	MOVQ $-1, AX                 // 0xFFFFFFFFFFFFFFFF

mlen_loop8:
	CMPQ DX, $8
	JB   short_buf
	MOVQ AX, (DI)
	ADDQ $8, DI
	SUBQ $8, DX
	SUBQ $2040, CX
	CMPQ CX, $2040
	JAE  mlen_loop8
	CMPQ CX, $255
	JB   mlen_last

mlen_loop:
	CMPQ DI, BX
	JAE  short_buf
	MOVB $0xFF, (DI)
	INCQ DI
	SUBQ $255, CX
	CMPQ CX, $255
	JAE  mlen_loop

mlen_last:
	CMPQ DI, BX
	JAE  short_buf
	MOVB CX, (DI)
	INCQ DI
	JMP  mlen_done
`)
}
