// Command encode generates lz4block's amd64 and arm64 fast block compressor
// assembly (encode_amd64.s and encode_arm64.s) from a single avo program using
// github.com/honeycombio/avo.
//
// Run it through go generate in internal/lz4block.
package main

import (
	. "github.com/honeycombio/avo/build"
	. "github.com/honeycombio/avo/operand"
	"github.com/honeycombio/avo/reg"
)

const (
	mfLimit     = 14
	prime6bytes = 227718039650203
)

func main() {
	ConstraintExpr("gc,!noasm,!nounsafe,!purego")

	genCompressBlockChunk()

	Generate()
}

// genCompressBlockChunk emits compressBlockChunk, implementing the exact same
// fast block compression algorithm as compressBlockCoreGo in block.go and
// producing bit-for-bit identical output.
//
// If inUse is nil, all entries of the table count as set. The search loop is
// emitted twice, with and without the bitmap, and the rest is shared: a test of
// inUse at each lookup slows both down.
//
// One generator serves both amd64 and arm64, through honeycombio/avo's
// experimental arm64 lowering printer; where the two differ, Target chooses.
// State that the search loop does not update (dstPtr, dstEnd, sn, anchor,
// offset, mBase, lLen, stop) is in 8 8-byte stack slots, which leaves amd64 the
// registers for the search loop to use no memory but src and the tables.
// arm64 promotes the slots to R19-R26 via -arm64-promote-stack-slots.
func genCompressBlockChunk() {
	TEXT("compressBlockChunk", NOSPLIT, "func(dst, src []byte, table *[65536]uint16, inUse *[2048]uint32, si, stop, di, anchor int) (nextSi, nextDi, nextAnchor int)")
	Doc("compressBlockChunk is the fast block compression main loop, from si until it reaches stop.")

	// 8 8-byte stack slots (64-byte frame on amd64; all promoted to R19-R26 on arm64).
	dstPtrSlot := AllocLocal(8) // current dst pointer (loaded during match emit)
	dstEndSlot := AllocLocal(8) // &dst[0] + len(dst)
	snSlot := AllocLocal(8)     // len(src) - mfLimit
	anchorSlot := AllocLocal(8) // current literal anchor index
	offSlot := AllocLocal(8)    // matched offset (match emit)
	slot1 := AllocLocal(8)      // mBase (match extend)
	slot2 := AllocLocal(8)      // lLen (match emit)
	stopSlot := AllocLocal(8)   // position at which to return, at most sn

	dstInit := GP64()
	dstLen := GP64()
	Load(Param("dst").Base(), dstInit)
	Load(Param("dst").Len(), dstLen)
	ADDQ(dstInit, dstLen)
	MOVQ(dstLen, dstEndSlot)
	diInit := GP64()
	Load(Param("di"), diInit)
	ADDQ(diInit, dstInit)
	MOVQ(dstInit, dstPtrSlot)

	srcBase := GP64()
	snInit := GP64()
	Load(Param("src").Base(), srcBase)
	Load(Param("src").Len(), snInit)
	SUBQ(U8(mfLimit), snInit)
	MOVQ(snInit, snSlot)

	table := GP64()
	inUse := GP64()
	prime := GP64()
	Load(Param("table"), table)
	Load(Param("inUse"), inUse)
	MOVQ(U64(prime6bytes<<16&(1<<64-1)), prime)

	si := GP64()
	initTmp := GP64()
	Load(Param("stop"), initTmp)
	MOVQ(initTmp, stopSlot)
	Load(Param("anchor"), initTmp)
	MOVQ(initTmp, anchorSlot)
	Load(Param("si"), si)

	// Shared registers across match-check / match-extend / emit labels.
	offset := GP64()
	fwdRef := GP64()
	fwdLimit := GP64()
	diff := GP64()
	mLenEmit := GP64()
	lLen := GP64()
	dstPtr := GP64()
	dstEnd := GP64()
	tok := GP64()

	// Constants for the hash table lookups.
	b := bits{inUse: inUse, zero: GP64()}
	XORQ(b.zero, b.zero)
	if Target() == "arm64" {
		b.one = GP64()
		MOVL(U32(1), b.one.As32())
	}
	TESTQ(inUse, inUse)
	JZ(LabelRef("loop_nobits"))

	search := func(suffix string, b bits) {
		Comment("Every jump to loop has checked that si < sn.")
		Label("loop" + suffix)

		Comment("Load 8 bytes at src[si] for 3-way hash and match check.")
		match := GP64()
		MOVQ(Mem{Base: srcBase, Index: si, Scale: 1}, match)

		Comment("h1 = blockHash(match), h2 = blockHash(match >> 8).")
		h1 := GP64()
		MOVQ(match, h1)
		emitBlockHashInPlace(h1, prime)

		h2 := GP64()
		MOVQ(match, h2)
		SHRQ(U8(8), h2)
		emitBlockHashInPlace(h2, prime)

		Comment("entry1 = get(h1), put(h1, si).")
		entry1, entry2 := GP64(), GP64()
		MOVWQZX(Mem{Base: table, Index: h1, Scale: 2}, entry1)
		b.getPut(h1, entry1)

		Comment("entry2 = get(h2) as it was before put(h1): if h2 is h1, that is entry1. Then put(h2, si+1).")
		MOVWQZX(Mem{Base: table, Index: h2, Scale: 2}, entry2)
		MOVW(si.As16(), Mem{Base: table, Index: h1, Scale: 2})
		b.getPut(h2, entry2)
		if b.inUse != nil {
			// Without the bitmap, both have loaded the same entry.
			CMPQ(h1, h2)
			CMOVQEQ(entry1, entry2)
		}
		siPlus1 := GP64()
		LEAQ(Mem{Base: si, Disp: 1}, siPlus1)
		MOVW(siPlus1.As16(), Mem{Base: table, Index: h2, Scale: 2})

		Comment("Check match 1 at si.")
		emitCheckMatch(match, si, entry1, srcBase, offset, "try_match2"+suffix, "match_found")

		Label("try_match2" + suffix)
		SHRQ(U8(8), match)
		emitCheckMatch(match, siPlus1, entry2, srcBase, offset, "try_match3"+suffix, "match_found_2")

		Label("try_match3" + suffix)
		SHRQ(U8(8), match)

		Comment("h3 = blockHash(match >> 16); combined get(h3) + put(h3, si+2).")
		h3 := GP64()
		MOVQ(match, h3)
		emitBlockHashInPlace(h3, prime)

		siPlus2 := GP64()
		LEAQ(Mem{Base: si, Disp: 2}, siPlus2)
		entry3 := GP64()
		MOVWQZX(Mem{Base: table, Index: h3, Scale: 2}, entry3)
		MOVW(siPlus2.As16(), Mem{Base: table, Index: h3, Scale: 2})
		b.getPut(h3, entry3)

		emitCheckMatch(match, siPlus2, entry3, srcBase, offset, "no_match"+suffix, "match_found_3")

		Label("no_match" + suffix)
		Comment("si += 4 + ((si + 2) - anchor) >> 7 (reusing siPlus2).")
		SUBQ(anchorSlot, siPlus2)
		SHRQ(U8(7), siPlus2)
		LEAQ(Mem{Base: si, Index: siPlus2, Scale: 1, Disp: 4}, si)
		CMPQ(si, stopSlot)
		JB(LabelRef("loop" + suffix))
		JMP(LabelRef("done"))
	}
	// Where the loop starts is worth up to 2.7% in blocks of 4 KiB on Neoverse
	// V3 and 1.3% on Sapphire Rapids. Of the offsets tried, 32 bytes was best on
	// arm64 and 64 bytes on amd64.
	if Target() == "arm64" {
		PCALIGN(U8(32))
	} else {
		PCALIGN(U8(64))
	}
	search("", b)

	Label("match_found_2")
	INCQ(si)
	JMP(LabelRef("match_found"))

	Label("match_found_3")
	ADDQ(U8(2), si)

	Label("match_found")
	Comment("Extend match backwards while si > anchor && si > offset && src[si-1] == src[si-offset-1].")
	mLen := GP64()
	backRef := GP64()
	MOVQ(U32(4), mLen)
	MOVQ(si, backRef)
	SUBQ(offset, backRef)

	Label("back_loop")
	CMPQ(si, anchorSlot)
	JBE(LabelRef("back_done"))
	TESTQ(backRef, backRef)
	JZ(LabelRef("back_done"))
	b1 := GP64()
	b2 := GP64()
	MOVBQZX(Mem{Base: srcBase, Index: si, Scale: 1, Disp: -1}, b1)
	MOVBQZX(Mem{Base: srcBase, Index: backRef, Scale: 1, Disp: -1}, b2)
	CMPL(b1.As32(), b2.As32())
	JNE(LabelRef("back_done"))
	DECQ(si)
	DECQ(backRef)
	INCQ(mLen)
	JMP(LabelRef("back_loop"))

	Label("back_done")
	lLenTmp := GP64()
	mBaseTmp := GP64()
	MOVQ(si, lLenTmp)
	SUBQ(anchorSlot, lLenTmp)
	MOVQ(lLenTmp, slot2)
	LEAQ(Mem{Base: si, Disp: 4}, mBaseTmp)
	MOVQ(mBaseTmp, slot1)
	ADDQ(mLen, si)

	Comment("Extend match forwards: fast 8-byte initial probe; long matches branch out-of-line.")
	MOVQ(si, fwdRef)
	SUBQ(offset, fwdRef)
	MOVQ(snSlot, fwdLimit)
	SUBQ(U8(8), fwdLimit)
	CMPQ(si, fwdLimit)
	JG(LabelRef("fwd_done"))
	MOVQ(Mem{Base: srcBase, Index: si, Scale: 1}, diff)
	XORQ(Mem{Base: srcBase, Index: fwdRef, Scale: 1}, diff)
	JZ(LabelRef("fwd_long"))

	Label("fwd_diff8")
	if Target() == "arm64" {
		// BSFQ also keeps its destination if the source is zero, which takes
		// two more instructions on arm64. The source is never zero here.
		ARM64("RBIT %0, %1; CLZ %1, %1", []Op{diff}, []Op{diff})
	} else {
		BSFQ(diff, diff)
	}
	SHRQ(U8(3), diff)
	ADDQ(diff, si)

	Label("fwd_done")
	MOVQ(si, mLenEmit)
	SUBQ(slot1, mLenEmit)
	MOVQ(slot2, lLen)
	MOVQ(dstPtrSlot, dstPtr)
	MOVQ(dstEndSlot, dstEnd)
	CMPQ(dstPtr, dstEnd)
	JAE(LabelRef("short_buf"))

	MOVQ(offset, offSlot)

	Comment("tok = min(mLen, 15).")
	fifteen := GP64()
	MOVQ(mLenEmit, tok)
	MOVQ(U32(15), fifteen)
	CMPQ(tok, U8(15))
	CMOVQHI(fifteen, tok)

	Comment("Encode token and literal length.")
	CMPQ(lLen, U8(15))
	JAE(LabelRef("lit_len_long"))
	SHLQ(U8(4), lLen)
	ORQ(lLen, tok)
	MOVB(tok.As8(), Mem{Base: dstPtr})
	INCQ(dstPtr)
	SHRQ(U8(4), lLen)

	Label("copy_literals")
	TESTQ(lLen, lLen)
	JZ(LabelRef("copy_lit_done"))
	avail := GP64()
	MOVQ(dstEnd, avail)
	SUBQ(dstPtr, avail)
	CMPQ(lLen, avail)
	JA(LabelRef("short_buf"))

	CMPQ(lLen, U8(16))
	JA(LabelRef("copy_lit_big"))

	Comment("1 <= lLen <= 16: single 16-byte copy if avail >= 16 and anchor+2 <= sn.")
	CMPQ(avail, U8(16))
	JB(LabelRef("copy_lit_small_tight"))
	anchorCur := GP64()
	srcLimCheck := GP64()
	MOVQ(anchorSlot, anchorCur)
	LEAQ(Mem{Base: anchorCur, Disp: 2}, srcLimCheck)
	CMPQ(srcLimCheck, snSlot)
	JA(LabelRef("copy_lit_small_tight"))
	srcLit := GP64()
	v0 := XMM()
	LEAQ(Mem{Base: srcBase, Index: anchorCur, Scale: 1}, srcLit)
	MOVOU(Mem{Base: srcLit}, v0)
	MOVOU(v0, Mem{Base: dstPtr})
	ADDQ(lLen, dstPtr)

	Label("copy_lit_done")
	MOVQ(si, anchorSlot)

	Comment("Encode 2-byte little-endian offset.")
	offAvail := GP64()
	MOVQ(dstEnd, offAvail)
	SUBQ(dstPtr, offAvail)
	CMPQ(offAvail, U8(2))
	JB(LabelRef("short_buf"))
	offVal := GP64()
	MOVQ(offSlot, offVal)
	MOVW(offVal.As16(), Mem{Base: dstPtr})
	ADDQ(U8(2), dstPtr)

	Comment("Encode match length part 2 if mLen >= 15.")
	CMPQ(mLenEmit, U8(15))
	JAE(LabelRef("mlen_long"))

	Label("mlen_done")
	MOVQ(dstPtr, dstPtrSlot)
	CMPQ(si, stopSlot)
	JAE(LabelRef("done"))

	Comment("Hash match end-2: put(blockHash(load64(src, si-2)), si-2).")
	hEnd := GP64()
	MOVQ(Mem{Base: srcBase, Index: si, Scale: 1, Disp: -2}, hEnd)
	emitBlockHashInPlace(hEnd, prime)
	siMinus2 := GP64()
	LEAQ(Mem{Base: si, Disp: -2}, siMinus2)
	MOVW(siMinus2.As16(), Mem{Base: table, Index: hEnd, Scale: 2})
	TESTQ(inUse, inUse)
	JZ(LabelRef("loop_nobits"))
	b.getPut(hEnd, nil)
	JMP(LabelRef("loop"))

	Label("done")
	dstFin := GP64()
	dstOrig := GP64()
	anchorFin := GP64()
	MOVQ(dstPtrSlot, dstFin)
	Load(Param("dst").Base(), dstOrig)
	SUBQ(dstOrig, dstFin)
	MOVQ(anchorSlot, anchorFin)
	Store(si, Return("nextSi"))
	Store(dstFin, Return("nextDi"))
	Store(anchorFin, Return("nextAnchor"))
	RET()

	Label("short_buf")
	negOne := GP64()
	zeroRet2 := GP64()
	MOVQ(I32(-1), negOne)
	XORQ(zeroRet2, zeroRet2)
	Store(zeroRet2, Return("nextSi"))
	Store(negOne, Return("nextDi"))
	Store(zeroRet2, Return("nextAnchor"))
	RET()

	Comment("Out-of-line cold and long paths to keep the hot match loop compact in L1i.")

	Label("fwd_long")
	Comment("Check a second 8-byte chunk before entering the 32-byte unrolled loop.")
	ADDQ(U8(8), si)
	ADDQ(U8(8), fwdRef)
	CMPQ(si, fwdLimit)
	JG(LabelRef("fwd_done"))
	MOVQ(Mem{Base: srcBase, Index: si, Scale: 1}, diff)
	XORQ(Mem{Base: srcBase, Index: fwdRef, Scale: 1}, diff)
	JNZ(LabelRef("fwd_diff8"))
	ADDQ(U8(8), si)
	ADDQ(U8(8), fwdRef)

	MOVQ(snSlot, fwdLimit)
	SUBQ(U8(32), fwdLimit)
	CMPQ(si, fwdLimit)
	JG(LabelRef("fwd_loop8_setup"))

	sPtr := GP64()
	rPtr := GP64()
	LEAQ(Mem{Base: srcBase, Index: si, Scale: 1}, sPtr)
	LEAQ(Mem{Base: srcBase, Index: fwdRef, Scale: 1}, rPtr)

	Label("fwd_loop32")
	for off, label := range []string{"fwd_diff8", "fwd_diff32_8", "fwd_diff32_16", "fwd_diff32_24"} {
		disp := off * 8
		MOVQ(Mem{Base: sPtr, Disp: disp}, diff)
		XORQ(Mem{Base: rPtr, Disp: disp}, diff)
		JNZ(LabelRef(label))
	}
	ADDQ(U8(32), sPtr)
	ADDQ(U8(32), rPtr)
	ADDQ(U8(32), si)
	CMPQ(si, fwdLimit)
	JLE(LabelRef("fwd_loop32"))

	MOVQ(si, fwdRef)
	SUBQ(offset, fwdRef)
	JMP(LabelRef("fwd_loop8_setup"))

	for i, label := range []string{"fwd_diff32_8", "fwd_diff32_16", "fwd_diff32_24"} {
		Label(label)
		ADDQ(U8((i+1)*8), si)
		JMP(LabelRef("fwd_diff8"))
	}

	Label("fwd_loop8_setup")
	MOVQ(snSlot, fwdLimit)
	SUBQ(U8(8), fwdLimit)

	Label("fwd_loop8")
	CMPQ(si, fwdLimit)
	JG(LabelRef("fwd_done"))
	MOVQ(Mem{Base: srcBase, Index: si, Scale: 1}, diff)
	XORQ(Mem{Base: srcBase, Index: fwdRef, Scale: 1}, diff)
	JNZ(LabelRef("fwd_diff8"))
	ADDQ(U8(8), si)
	ADDQ(U8(8), fwdRef)
	JMP(LabelRef("fwd_loop8"))

	Label("lit_len_long")
	ORQ(U32(0xF0), tok)
	MOVB(tok.As8(), Mem{Base: dstPtr})
	INCQ(dstPtr)
	litRem := GP64()
	MOVQ(lLen, litRem)
	SUBQ(U8(15), litRem)
	CMPQ(litRem, U32(255))
	JB(LabelRef("lit_len_last"))

	Label("lit_len_loop")
	CMPQ(dstPtr, dstEnd)
	JAE(LabelRef("short_buf"))
	MOVB(U8(0xFF), Mem{Base: dstPtr})
	INCQ(dstPtr)
	SUBQ(U32(255), litRem)
	CMPQ(litRem, U32(255))
	JAE(LabelRef("lit_len_loop"))

	Label("lit_len_last")
	CMPQ(dstPtr, dstEnd)
	JAE(LabelRef("short_buf"))
	MOVB(litRem.As8(), Mem{Base: dstPtr})
	INCQ(dstPtr)
	JMP(LabelRef("copy_literals"))

	Label("copy_lit_big")
	anchorBig := GP64()
	srcLitBig := GP64()
	MOVQ(anchorSlot, anchorBig)
	LEAQ(Mem{Base: srcBase, Index: anchorBig, Scale: 1}, srcLitBig)
	vBig0 := XMM()
	vBig1 := XMM()
	CMPQ(lLen, U8(32))
	JA(LabelRef("copy_lit_gt32"))
	Comment("17..32 literal bytes: two overlapping 16-byte copies.")
	MOVOU(Mem{Base: srcLitBig}, vBig0)
	MOVOU(Mem{Base: srcLitBig, Index: lLen, Scale: 1, Disp: -16}, vBig1)
	MOVOU(vBig0, Mem{Base: dstPtr})
	MOVOU(vBig1, Mem{Base: dstPtr, Index: lLen, Scale: 1, Disp: -16})
	ADDQ(lLen, dstPtr)
	JMP(LabelRef("copy_lit_done"))

	Label("copy_lit_gt32")
	rem := GP64()
	MOVQ(lLen, rem)

	Label("copy_lit_loop32")
	MOVOU(Mem{Base: srcLitBig, Disp: 0}, vBig0)
	MOVOU(Mem{Base: srcLitBig, Disp: 16}, vBig1)
	MOVOU(vBig0, Mem{Base: dstPtr, Disp: 0})
	MOVOU(vBig1, Mem{Base: dstPtr, Disp: 16})
	ADDQ(U8(32), srcLitBig)
	ADDQ(U8(32), dstPtr)
	SUBQ(U8(32), rem)
	CMPQ(rem, U8(32))
	JA(LabelRef("copy_lit_loop32"))

	CMPQ(rem, U8(16))
	JBE(LabelRef("copy_lit_tail16"))
	MOVOU(Mem{Base: srcLitBig}, vBig0)
	MOVOU(vBig0, Mem{Base: dstPtr})
	ADDQ(U8(16), srcLitBig)
	ADDQ(U8(16), dstPtr)
	SUBQ(U8(16), rem)

	Label("copy_lit_tail16")
	Comment("Overlapping copy of the final 16 bytes (1 <= rem <= 16).")
	MOVOU(Mem{Base: srcLitBig, Index: rem, Scale: 1, Disp: -16}, vBig0)
	MOVOU(vBig0, Mem{Base: dstPtr, Index: rem, Scale: 1, Disp: -16})
	ADDQ(rem, dstPtr)
	JMP(LabelRef("copy_lit_done"))

	Label("copy_lit_small_tight")
	anchorSmall := GP64()
	srcLitSmall := GP64()
	byteTmp := GP64()
	MOVQ(anchorSlot, anchorSmall)
	LEAQ(Mem{Base: srcBase, Index: anchorSmall, Scale: 1}, srcLitSmall)

	Label("copy_lit_byte_loop")
	MOVBQZX(Mem{Base: srcLitSmall}, byteTmp)
	MOVB(byteTmp.As8(), Mem{Base: dstPtr})
	INCQ(srcLitSmall)
	INCQ(dstPtr)
	DECQ(lLen)
	JNZ(LabelRef("copy_lit_byte_loop"))
	JMP(LabelRef("copy_lit_done"))

	Label("mlen_long")
	SUBQ(U8(15), mLenEmit)
	CMPQ(mLenEmit, U32(255))
	JB(LabelRef("mlen_last"))

	Comment("Fast path for very long matches: write 8x 0xFF at a time while mLen >= 2040.")
	CMPQ(mLenEmit, U32(2040))
	JB(LabelRef("mlen_loop"))
	mAvail := GP64()
	allFF := GP64()
	MOVQ(dstEnd, mAvail)
	SUBQ(dstPtr, mAvail)
	MOVQ(I32(-1), allFF)

	Label("mlen_loop8")
	CMPQ(mAvail, U8(8))
	JB(LabelRef("short_buf"))
	MOVQ(allFF, Mem{Base: dstPtr})
	ADDQ(U8(8), dstPtr)
	SUBQ(U8(8), mAvail)
	SUBQ(U32(2040), mLenEmit)
	CMPQ(mLenEmit, U32(2040))
	JAE(LabelRef("mlen_loop8"))
	CMPQ(mLenEmit, U32(255))
	JB(LabelRef("mlen_last"))

	Label("mlen_loop")
	CMPQ(dstPtr, dstEnd)
	JAE(LabelRef("short_buf"))
	MOVB(U8(0xFF), Mem{Base: dstPtr})
	INCQ(dstPtr)
	SUBQ(U32(255), mLenEmit)
	CMPQ(mLenEmit, U32(255))
	JAE(LabelRef("mlen_loop"))

	Label("mlen_last")
	CMPQ(dstPtr, dstEnd)
	JAE(LabelRef("short_buf"))
	MOVB(mLenEmit.As8(), Mem{Base: dstPtr})
	INCQ(dstPtr)
	JMP(LabelRef("mlen_done"))

	search("_nobits", bits{})

	// This aligns the function to 64 bytes, so that where the linker puts it
	// does not move its loops across cache lines. At the end, after a jump,
	// the padding moves no instructions and never executes.
	PCALIGN(U8(64))
}

// emitBlockHashInPlace replaces r with blockHash(r) = ((r << 16) * prime6bytes) >> 48.
// prime holds prime6bytes << 16, which gives the same product modulo 2^64
// without the shift.
func emitBlockHashInPlace(r, prime reg.GPVirtual) {
	IMULQ(prime, r)
	SHRQ(U8(48), r)
}

// bits reads and updates inUse, the bitmap of the hash table entries that are
// set. amd64 tests and sets a bit of a word in one instruction; arm64 has
// none for that, but shifts by a register cheaply, so it uses a mask there.
// Its zero value is for a table without a bitmap.
type bits struct {
	inUse, zero, one reg.GPVirtual
}

// getPut sets the bit for h in inUse. If entry is not nil, it first zeroes
// entry unless the bit was set.
func (b bits) getPut(h, entry reg.GPVirtual) {
	if b.inUse == nil {
		return
	}
	wordIdx, word := GP64(), GP64()
	MOVQ(h, wordIdx)
	SHRQ(U8(5), wordIdx)
	MOVL(Mem{Base: b.inUse, Index: wordIdx, Scale: 4}, word.As32())
	if Target() == "amd64" {
		// The bit index is taken modulo 32.
		BTSL(h.As32(), word.As32())
		if entry != nil {
			CMOVQCC(b.zero, entry)
		}
	} else {
		mask := GP64()
		ARM64("LSLW %0, %1, %2", []Op{h, b.one}, []Op{mask})
		if entry != nil {
			TESTL(mask.As32(), word.As32())
			CMOVQEQ(b.zero, entry)
		}
		ORL(mask.As32(), word.As32())
	}
	MOVL(word.As32(), Mem{Base: b.inUse, Index: wordIdx, Scale: 4})
}

// emitCheckMatch computes offset = uint16(pos - entry), branches to missLabel if
// offset == 0, and branches to hitLabel if uint32(match) == load32(src, pos-offset).
func emitCheckMatch(match, pos, entry, srcBase, offset reg.GPVirtual, missLabel, hitLabel string) {
	ref := GP64()
	MOVQ(pos, offset)
	SUBQ(entry, offset)
	ANDQ(U32(0xFFFF), offset)
	JZ(LabelRef(missLabel))
	MOVQ(pos, ref)
	SUBQ(offset, ref)
	CMPL(match.As32(), Mem{Base: srcBase, Index: ref, Scale: 1})
	JE(LabelRef(hitLabel))
}
