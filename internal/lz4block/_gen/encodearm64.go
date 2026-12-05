package main

// encodeARM64 generates the arm64 assembly fast block compressor
// (compressBlockCore). It implements the exact same algorithm as
// compressBlockCoreGo in block.go and produces bit-for-bit identical output.
//
// Register allocation (zero stack spills):
//
//	R0   dstPtr
//	R1   dstOrig (&dst[0])
//	R2   dstEnd  (&dst[0] + len(dst))
//	R3   srcBase (&src[0])
//	R4   sn = len(src) - mfLimit
//	R5   si (current source index)
//	R6   anchor (source index of pending literals)
//	R7   &table[0]  (*[65536]uint16)
//	R8   &inUse[0]  (*[2048]uint32)
//	R9   prime6bytes (227718039650203)
//	R10  match (64-bit load)
//	R11  h1 / scratch
//	R12  h2 / scratch
//	R13  entry1 / mBase / scratch
//	R14  entry2 / lLen / scratch
//	R15  offset
//	R16..R17, R19..R21, R24  scratch
//	R22  snPtr = srcBase + sn
//	R23  const 1 (for bitmask shifts)
//	R25  const 15 (for min(mLen, 15))
func encodeARM64(a *asm) {
	a.I(`
//go:build gc && !noasm && !nounsafe && !purego

#include "textflag.h"

#define MF_LIMIT     14
#define PRIME6BYTES  227718039650203

// func compressBlockCore(dst, src []byte, table *[htSize]uint16, inUse *[htSize/32]uint32) (di, anchor int)
TEXT ·compressBlockCore(SB), NOSPLIT, $0-80
	LDP  dst_base+0(FP), (R1, R2)
	MOVD R1, R0
	ADD  R1, R2                  // dstEnd = dstOrig + len(dst)

	LDP  src_base+24(FP), (R3, R4)
	SUBS $MF_LIMIT, R4           // sn = len(src) - mfLimit
	BLE  done_zero

	LDP  table+48(FP), (R7, R8)  // R7 = table, R8 = inUse
	MOVD $PRIME6BYTES, R9
	ADD  R4, R3, R22             // snPtr = srcBase + sn
	MOVD $1, R23                 // const 1
	MOVD $15, R25                // const 15
	MOVD $0, R5                  // si = 0
	MOVD $0, R6                  // anchor = 0

loop:
	CMP R4, R5                   // si - sn
	BHS done

	// Load 8 bytes at src[si].
	MOVD (R3)(R5), R10

	// h1 = blockHash(match) -> R11
	LSL $16, R10, R11
	MUL R9, R11, R11
	LSR $48, R11, R11

	// h2 = blockHash(match >> 8) -> R12
	LSR $8, R10, R12
	LSL $16, R12, R12
	MUL R9, R12, R12
	LSR $48, R12, R12

	// Read entry1 = get(h1) before any puts.
	LSR   $5, R11, R16           // wordIdx1 = h1 >> 5
	LSLW  R11, R23, R17          // bitMask1 = 1 << (h1 & 31)
	MOVWU (R8)(R16<<2), R19      // inUse1 = inUse[wordIdx1]
	MOVHU (R7)(R11<<1), R13      // table[h1]
	TSTW  R17, R19
	CSEL  EQ, ZR, R13, R13       // entry1 = 0 if not inUse

	// Read entry2 = get(h2) before any puts.
	LSR   $5, R12, R20           // wordIdx2 = h2 >> 5
	LSLW  R12, R23, R21          // bitMask2 = 1 << (h2 & 31)
	MOVWU (R8)(R20<<2), R15      // inUse2 = inUse[wordIdx2]
	MOVHU (R7)(R12<<1), R14      // table[h2]
	TSTW  R21, R15
	CSEL  EQ, ZR, R14, R14       // entry2 = 0 if not inUse

	// put(h1, si)
	MOVH R5, (R7)(R11<<1)
	ORRW R17, R19, R19
	MOVW R19, (R8)(R16<<2)

	// put(h2, si+1) — if wordIdx1 == wordIdx2, reuse updated R19 (no reload).
	CMP  R16, R20
	CSEL EQ, R19, R15, R15
	ORRW R21, R15, R15
	ADD  $1, R5, R16
	MOVH R16, (R7)(R12<<1)
	MOVW R15, (R8)(R20<<2)

	// Check match 1 at si.
	SUB   R13, R5, R15           // si - entry1
	AND   $0xFFFF, R15           // offset1
	CBZ   R15, try_match2
	SUB   R15, R5, R16           // ref1 = si - offset1
	MOVWU (R3)(R16), R17
	CMPW  R10, R17
	BEQ   match_found

try_match2:
	ADD   $1, R5                 // si += 1
	LSR   $8, R10, R10           // match >> 8
	SUB   R14, R5, R15           // (si+1) - entry2
	AND   $0xFFFF, R15           // offset2
	CBZ   R15, try_match3
	SUB   R15, R5, R16           // ref2 = (si+1) - offset2
	MOVWU (R3)(R16), R17
	CMPW  R10, R17
	BEQ   match_found

try_match3:
	ADD $1, R5                   // si += 2
	LSR $8, R10, R10             // match >> 16

	// h3 = blockHash(match >> 16) -> R11
	LSL $16, R10, R11
	MUL R9, R11, R11
	LSR $48, R11, R11

	// Combined get(h3) + put(h3, si).
	LSR   $5, R11, R16           // wordIdx3 = h3 >> 5
	LSLW  R11, R23, R17          // bitMask3 = 1 << (h3 & 31)
	MOVWU (R8)(R16<<2), R19      // inUse3 = inUse[wordIdx3]
	MOVHU (R7)(R11<<1), R13      // old table[h3]
	MOVH  R5, (R7)(R11<<1)       // table[h3] = uint16(si)
	TSTW  R17, R19
	CSEL  EQ, ZR, R13, R13       // entry3
	ORRW  R17, R19, R19
	MOVW  R19, (R8)(R16<<2)      // inUse[wordIdx3] |= bitMask3

	SUB   R13, R5, R15           // (si+2) - entry3
	AND   $0xFFFF, R15           // offset3
	CBZ   R15, no_match
	SUB   R15, R5, R16           // ref3 = (si+2) - offset3
	MOVWU (R3)(R16), R17
	CMPW  R10, R17
	BEQ   match_found

no_match:
	// si += 2 + (si - anchor) >> 7
	SUB R6, R5, R16
	ADD $2, R5
	ADD R16>>7, R5, R5
	B   loop

match_found:
	// R15 = offset (1..65535), R5 = match position.
	// Extend backwards while si > anchor && si > offset && src[si-1] == src[si-offset-1].
	MOVD $4, R11                 // mLen = 4
	SUB  R15, R5, R16            // tOff+1 = si - offset

back_loop:
	CMP   R6, R5                 // si - anchor
	BLS   back_done
	CBZ   R16, back_done
	SUB   $1, R5, R17
	SUB   $1, R16, R19
	MOVBU (R3)(R17), R20
	MOVBU (R3)(R19), R21
	CMPW  R20, R21
	BNE   back_done
	MOVD  R17, R5
	MOVD  R19, R16
	ADD   $1, R11
	B     back_loop

back_done:
	SUB R6, R5, R14              // lLen = si - anchor
	ADD $4, R5, R13              // mBase = si + minMatch
	ADD R11, R5                  // si += mLen

	// Extend forwards: fast 16-byte initial probe; long matches branch
	// out-of-line to the 32-byte unrolled loop to keep the hot path compact.
	ADD R5, R3, R16              // sPtr = srcBase + si
	SUB R15, R16, R17            // rPtr = sPtr - offset
	SUB R16, R22, R12            // remaining = snPtr - sPtr (signed)
	CMP $16, R12
	BLT fwd_tail8

	LDP  (R16), (R19, R20)
	LDP  (R17), (R11, R10)
	EOR  R11, R19, R19
	CBNZ R19, fwd_diff_cur
	EOR  R10, R20, R19
	CBNZ R19, fwd_diff_cur8
	ADD  $16, R16
	ADD  $16, R17
	B    fwd_long

fwd_diff_cur8:
	ADD  $8, R16

fwd_diff_cur:
	SUB  R3, R16, R5
	RBIT R19, R19
	CLZ  R19, R19
	ADD  R19>>3, R5, R5
	B    fwd_done

fwd_tail8:
	SUB  R3, R16, R5             // si = sPtr - srcBase
	SUB  $8, R4, R12             // sn - 8 (signed)
	CMP  R12, R5
	BGT  fwd_done
	MOVD (R16), R19
	MOVD (R17), R20
	EOR  R20, R19, R19
	CBNZ R19, fwd_diff8
	ADD  $8, R5
	B    fwd_done

fwd_diff8:
	RBIT R19, R19
	CLZ  R19, R19
	ADD  R19>>3, R5, R5

fwd_done:
	// R11 = mLen = si - mBase; R14 = lLen; R15 = offset.
	SUB R13, R5, R11
	CMP R2, R0                   // dstPtr - dstEnd
	BHS short_buf

	// tok = min(mLen, 15) in R12.
	CMP  $15, R11
	CSEL LO, R11, R25, R12

	// Encode token + literal length.
	CMP $15, R14
	BHS lit_len_long
	ORR R14<<4, R12, R12
	MOVB.P R12, 1(R0)

copy_literals:
	// R14 = lLen, R6 = anchor, R0 = dstPtr, R2 = dstEnd.
	CBZ R14, copy_lit_done
	SUB R0, R2, R17              // avail = dstEnd - dstPtr
	CMP R17, R14                 // lLen - avail
	BHI short_buf

	ADD R6, R3, R16              // srcLit = srcBase + anchor
	CMP $16, R14
	BHI copy_lit_big

	// 1 <= lLen <= 16: single 16-byte copy if avail >= 16 and anchor+2 <= sn.
	CMP $16, R17
	BLO copy_lit_byte_loop
	ADD $2, R6, R19
	CMP R4, R19                  // (anchor+2) - sn
	BHI copy_lit_byte_loop
	LDP (R16), (R19, R20)
	STP (R19, R20), (R0)
	ADD R14, R0

copy_lit_done:
	MOVD R5, R6                  // anchor = si

	// Encode 2-byte little-endian offset.
	SUB    R0, R2, R17
	CMP    $2, R17
	BLO    short_buf
	MOVH.P R15, 2(R0)

	// Encode match length part 2 (if mLen >= 15).
	CMP $15, R11
	BHS mlen_long

mlen_done:
	// Stop if we can no longer load next values.
	CMP R4, R5                   // si - sn
	BHS done

	// Hash match end-2: put(blockHash(load64(src, si-2)), si-2).
	SUB   $2, R5, R16            // si - 2
	MOVD  (R3)(R16), R11
	LSL   $16, R11, R11
	MUL   R9, R11, R11
	LSR   $48, R11, R11          // h
	MOVH  R16, (R7)(R11<<1)
	LSR   $5, R11, R17
	LSLW  R11, R23, R19
	MOVWU (R8)(R17<<2), R20
	ORRW  R19, R20, R20
	MOVW  R20, (R8)(R17<<2)
	B     loop

done:
	SUB  R1, R0, R0              // di = dstPtr - dstOrig
	MOVD R0, di+64(FP)
	MOVD R6, anchor+72(FP)
	RET

done_zero:
	MOVD ZR, di+64(FP)
	MOVD ZR, anchor+72(FP)
	RET

short_buf:
	MOVD $-1, R0
	MOVD R0, di+64(FP)
	MOVD ZR, anchor+72(FP)
	RET

// --- Out-of-line cold/long paths (keep hot match loop compact in L1i) ---

fwd_long:
	SUB  R16, R22, R12
	CMP  $32, R12
	BLT  fwd_loop16_check
	SUB  $32, R22, R12           // snPtr - 32 (safe: snPtr - sPtr >= 32)

fwd_loop32:
	LDP  (R16), (R19, R20)
	LDP  (R17), (R11, R10)
	EOR  R11, R19, R19
	EOR  R10, R20, R20
	LDP  16(R16), (R11, R10)
	LDP  16(R17), (R21, R24)
	EOR  R21, R11, R11
	EOR  R24, R10, R10
	ORR  R19, R20, R21
	ORR  R11, R10, R24
	ORR  R21, R24, R21
	CBNZ R21, fwd_diff32
	ADD  $32, R16
	ADD  $32, R17
	CMP  R12, R16
	BLS  fwd_loop32

fwd_loop16_check:
	SUB  R16, R22, R12
	CMP  $16, R12
	BLT  fwd_tail8
	LDP  (R16), (R19, R20)
	LDP  (R17), (R11, R10)
	EOR  R11, R19, R19
	CBNZ R19, fwd_diff_cur
	EOR  R10, R20, R19
	CBNZ R19, fwd_diff_cur8
	ADD  $16, R16
	ADD  $16, R17
	B    fwd_tail8

fwd_diff32:
	CBNZ R19, fwd_diff_cur
	CBNZ R20, fwd_diff32_8
	CBNZ R11, fwd_diff32_16
	MOVD R10, R19
	ADD  $24, R16
	B    fwd_diff_cur

fwd_diff32_8:
	MOVD R20, R19
	B    fwd_diff_cur8

fwd_diff32_16:
	MOVD R11, R19
	ADD  $16, R16
	B    fwd_diff_cur

lit_len_long:
	ORR    $0xF0, R12, R12
	MOVB.P R12, 1(R0)
	SUB    $15, R14, R16         // l = lLen - 15
	CMP    $255, R16
	BLO    lit_len_last
	MOVD   $0xFF, R17

lit_len_loop:
	CMP    R2, R0
	BHS    short_buf
	MOVB.P R17, 1(R0)
	SUB    $255, R16
	CMP    $255, R16
	BHS    lit_len_loop

lit_len_last:
	CMP    R2, R0
	BHS    short_buf
	MOVB.P R16, 1(R0)
	B      copy_literals

copy_lit_big:
	// lLen > 16. Fast path for 17..32 bytes: two overlapping 16-byte copies.
	CMP $32, R14
	BHI copy_lit_gt32
	LDP (R16), (R19, R20)
	ADD R14, R16
	LDP -16(R16), (R21, R24)
	STP (R19, R20), (R0)
	ADD R14, R0
	STP (R21, R24), -16(R0)
	B   copy_lit_done

copy_lit_gt32:
	MOVD R14, R17                // remaining = lLen

copy_lit_loop32:
	LDP (R16), (R19, R20)
	LDP 16(R16), (R21, R24)
	STP (R19, R20), (R0)
	STP (R21, R24), 16(R0)
	ADD $32, R16
	ADD $32, R0
	SUB $32, R17
	CMP $32, R17
	BHI copy_lit_loop32

	CMP $16, R17
	BLS copy_lit_tail16
	LDP.P 16(R16), (R19, R20)
	STP.P (R19, R20), 16(R0)
	SUB   $16, R17

copy_lit_tail16:
	// Overlapping copy of final 16 bytes (1 <= R17 <= 16).
	ADD R17, R16
	LDP -16(R16), (R19, R20)
	ADD R17, R0
	STP (R19, R20), -16(R0)
	B   copy_lit_done

copy_lit_byte_loop:
	MOVBU.P 1(R16), R19
	MOVB.P  R19, 1(R0)
	SUBS    $1, R14
	BNE     copy_lit_byte_loop
	B       copy_lit_done

mlen_long:
	SUB $15, R11
	CMP $255, R11
	BLO mlen_last

	// Fast path for very long matches: write 8x 0xFF at a time while mLen >= 2040.
	CMP  $2040, R11
	BLO  mlen_byte_setup
	SUB  R0, R2, R16             // avail = dstEnd - dstPtr
	MOVD $-1, R17                // 0xFFFFFFFFFFFFFFFF

mlen_loop8:
	CMP    $8, R16
	BLO    short_buf
	MOVD.P R17, 8(R0)
	SUB    $8, R16
	SUB    $2040, R11
	CMP    $2040, R11
	BHS    mlen_loop8
	CMP    $255, R11
	BLO    mlen_last

mlen_byte_setup:
	MOVD   $0xFF, R17

mlen_loop:
	CMP    R2, R0
	BHS    short_buf
	MOVB.P R17, 1(R0)
	SUB    $255, R11
	CMP    $255, R11
	BHS    mlen_loop

mlen_last:
	CMP    R2, R0
	BHS    short_buf
	MOVB.P R11, 1(R0)
	B      mlen_done
`)
}
