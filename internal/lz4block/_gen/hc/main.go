// Command hc generates the high compression match finder (hc_amd64.s and hc_arm64.s) from a single avo program.
//
// Run it through go generate in internal/lz4block.
package main

import (
	"fmt"

	. "github.com/honeycombio/avo/build"
	. "github.com/honeycombio/avo/operand"
	"github.com/honeycombio/avo/reg"
)

const (
	winMask = 1<<16 - 1
	prime   = 2654435761
)

func main() {
	ConstraintExpr("gc,!noasm,!nounsafe,!purego")
	for _, t := range []table{{16, 2}, {32, 4}} {
		t.genNext()
	}
	Generate()
}

// table describes the entries of the hash and chain tables.
type table struct {
	bits  int
	scale uint8
}

func (t table) load(base, index, dst reg.GPVirtual) {
	m := Mem{Base: base, Index: index, Scale: t.scale}
	if t.bits == 16 {
		MOVWQZX(m, dst)
	} else {
		MOVL(m, dst.As32())
	}
}

func (t table) store(src, base, index reg.GPVirtual) {
	m := Mem{Base: base, Index: index, Scale: t.scale}
	if t.bits == 16 {
		MOVW(src.As16(), m)
	} else {
		MOVL(src.As32(), m)
	}
}

// slot masks a position to its index in the chain table. 16-bit positions
// are their own index.
func (t table) slot(pos reg.GPVirtual) reg.GPVirtual {
	if t.bits == 16 {
		return pos
	}
	s := GP64()
	MOVWQZX(pos.As16(), s)
	return s
}

// hash computes blockHashHC of the 4 bytes in w into h.
func hash(w, mul, h reg.GPVirtual) {
	MOVL(w.As32(), h.As32())
	IMULL(mul.As32(), h.As32())
	SHRL(U8(16), h.As32())
}

// firstByte replaces x, which is not zero, with the number of zero bytes at
// its low end.
func firstByte(x reg.GPVirtual) {
	if Target() == "arm64" {
		// BSFQ also keeps its destination if the source is zero, which takes
		// two more instructions on arm64.
		ARM64("RBIT %0, %1; CLZ %1, %1", []Op{x}, []Op{x})
	} else {
		BSFQ(x, x)
	}
	SHRQ(U8(3), x)
}

// lastByte is firstByte for the high end.
func lastByte(x reg.GPVirtual) {
	if Target() == "arm64" {
		ARM64("CLZ %0, %1", []Op{x}, []Op{x})
	} else {
		BSRQ(x, x)
		XORQ(U8(63), x)
	}
	SHRQ(U8(3), x)
}

// genNext emits nextGo. State that the chain walk does not use is kept in
// stack slots, which arm64 promotes to registers.
func (t table) genNext() {
	TEXT(fmt.Sprintf("hcNext%d", t.bits), NOSPLIT,
		fmt.Sprintf("func(src *byte, hash, chain *[65536]uint%d, seqs *[3]uint32, from, si, low, sn, longest, depth, room int) (size, searched int)", t.bits))
	Doc(fmt.Sprintf("hcNext%d is nextGo for %d-bit tables. It has room for room bytes of matches at seqs, and returns the size of those it put there.", t.bits, t.bits))

	siSlot, lowSlot, seqSlot := AllocLocal(8), AllocLocal(8), AllocLocal(8)
	maxLenSlot, maxBackSlot := AllocLocal(8), AllocLocal(8)
	bestSlot, backSlot, offsetSlot := AllocLocal(8), AllocLocal(8), AllocLocal(8)

	src, chain, si := GP64(), GP64(), GP64()
	Load(Param("src"), src)
	Load(Param("chain"), chain)
	Load(Param("si"), si)
	for _, p := range []struct {
		name string
		slot Mem
	}{{"low", lowSlot}, {"longest", bestSlot}, {"seqs", seqSlot}} {
		r := GP64()
		Load(Param(p.name), r)
		MOVQ(r, p.slot)
	}
	from := GP64()
	{
		zero := GP64()
		XORQ(zero, zero)
		MOVQ(zero, offsetSlot)
	}
	Load(Param("from"), from)
	CMPQ(from, si)
	JGE(LabelRef("search"))
	Label("add")
	{
		hashT, mul := GP64(), GP64()
		Load(Param("hash"), hashT)
		MOVL(U32(prime), mul.As32())
		Label("insert")
		h, prev := GP64(), GP64()
		MOVL(Mem{Base: src, Index: from, Scale: 1}, h.As32())
		IMULL(mul.As32(), h.As32())
		SHRL(U8(16), h.As32())
		t.load(hashT, h, prev)
		t.store(from, hashT, h)
		t.store(prev, chain, t.slot(from))
		INCQ(from)
		CMPQ(from, si)
		JB(LabelRef("insert"))
	}

	Label("search")
	cand, tail := GP64(), GP64()
	{
		mul, h, ht := GP64(), GP64(), GP64()
		Load(Param("hash"), ht)
		MOVL(U32(prime), mul.As32())
		MOVL(Mem{Base: src, Index: si, Scale: 1}, tail.As32())
		hash(tail, mul, h)
		t.load(ht, h, cand)
		t.store(si, ht, h)
		t.store(cand, chain, t.slot(si))
	}
	MOVQ(si, siSlot)
	TESTQ(cand, cand)
	JZ(LabelRef("miss"))
	Comment("Candidates must be above bound = max(si-65536, 0).")
	bound := GP64()
	if t.bits == 16 {
		XORQ(bound, bound)
	} else {
		z := GP64()
		XORQ(z, z)
		MOVQ(si, bound)
		SUBQ(U32(winMask+1), bound)
		CMOVQLT(z, bound)
		CMPQ(cand, bound)
		JBE(LabelRef("miss"))
	}

	Comment("maxLen = (sn - si + 7) &^ 7.")
	{
		m := GP64()
		Load(Param("sn"), m)
		SUBQ(si, m)
		ADDQ(U8(7), m)
		ANDQ(I8(-8), m)
		MOVQ(m, maxLenSlot)
	}

	// The walk is bound by the dependent chain loads, so each iteration
	// starts the next one first. A candidate can only improve on the match
	// if it has the 4 bytes that end at the current match length, tail, so
	// one compare rejects most. They are at cand+srcEnd in the candidate.
	tries, cur, srcEnd, next := GP64(), GP64(), GP64(), GP64()
	Load(Param("depth"), tries)
	LEAQ(Mem{Base: src, Index: si, Scale: 1}, cur)
	MOVQ(src, srcEnd)
	Comment("maxBack = si - low, and end = longest - maxBack - 3, if positive.")
	{
		m, end := GP64(), GP64()
		MOVQ(lowSlot, end)
		MOVQ(si, m)
		SUBQ(end, m)
		MOVQ(m, maxBackSlot)
		MOVQ(bestSlot, end)
		SUBQ(U8(3), end)
		SUBQ(m, end)
		JLE(LabelRef("walk"))
		ADDQ(end, srcEnd)
		MOVL(Mem{Base: cur, Index: end, Scale: 1}, tail.As32())
	}

	Label("walk")
	t.load(chain, t.slot(cand), next)
	CMPL(tail.As32(), Mem{Base: srcEnd, Index: cand, Scale: 1})
	JEQ(LabelRef("compare"))
	Label("reject")
	MOVQ(next, cand)
	DECQ(tries)
	JZ(LabelRef("walked"))
	CMPQ(cand, bound)
	JA(LabelRef("walk"))

	Label("walked")
	{
		off := GP64()
		MOVQ(offsetSlot, off)
		TESTQ(off, off)
		JNZ(LabelRef("found"))
	}

	Label("miss")
	{
		longest := GP64()
		MOVQ(siSlot, si)
		MOVQ(bestSlot, longest)
		CMPQ(longest, U8(3))
		JNE(LabelRef("none"))
		Comment("si += 1 + (si-low)>>7.")
		skip, end := GP64(), GP64()
		MOVQ(si, skip)
		SUBQ(lowSlot, skip)
		SHRQ(U8(7), skip)
		LEAQ(Mem{Base: si, Index: skip, Scale: 1, Disp: 1}, si)
		Load(Param("sn"), end)
		CMPQ(si, end)
		JL(LabelRef("search"))
	}
	Label("none")
	{
		r, q := GP64(), GP64()
		MOVQ(siSlot, r)
		Store(r, Return("searched"))
		MOVQ(seqSlot, r)
		Load(Param("seqs"), q)
		SUBQ(q, r)
		Store(r, Return("size"))
		RET()
	}

	Label("compare")
	Comment("Most matches end within 8 bytes, both ways. Compare those first, without loops: few candidates are better.")
	ml, diff, total, backN := GP64(), GP64(), GP64(), GP64()
	{
		CMPQ(cand, U8(8))
		JB(LabelRef("first"))
		LEAQ(Mem{Base: src, Index: cand, Scale: 1}, cand)
		before, b := GP64(), GP64()
		MOVQ(Mem{Base: cand}, diff)
		XORQ(Mem{Base: cur}, diff)
		JZ(LabelRef("long"))
		MOVQ(Mem{Base: cand, Disp: -8}, before)
		XORQ(Mem{Base: cur, Disp: -8}, before)
		JZ(LabelRef("long"))
		firstByte(diff)
		lastByte(before)
		MOVQ(diff, ml)
		MOVQ(maxBackSlot, b)
		CMPQ(before, b)
		CMOVQLT(before, b)
		LEAQ(Mem{Base: ml, Index: b, Scale: 1}, total)
		CMPQ(total, bestSlot)
		JBE(LabelRef("reject"))
		MOVQ(b, backN)
		JMP(LabelRef("better"))
	}
	Label("first")
	LEAQ(Mem{Base: src, Index: cand, Scale: 1}, cand)
	Label("long")
	XORQ(ml, ml)
	Label("compare8")
	MOVQ(Mem{Base: cand, Index: ml, Scale: 1}, diff)
	XORQ(Mem{Base: cur, Index: ml, Scale: 1}, diff)
	JNZ(LabelRef("differ"))
	ADDQ(U8(8), ml)
	CMPQ(ml, maxLenSlot)
	JB(LabelRef("compare8"))
	JMP(LabelRef("backward"))

	Label("differ")
	firstByte(diff)
	ADDQ(diff, ml)
	most := GP64()
	MOVQ(maxBackSlot, most)
	ADDQ(ml, most)
	CMPQ(most, bestSlot)
	JBE(LabelRef("reject"))

	Label("backward")
	Comment("Extend the match back by up to min(maxBack, cand) bytes. left is what remains of them.")
	// cand and cur are pointers here, and go back with the match.
	left := GP64()
	{
		c := GP64()
		MOVQ(cand, c)
		SUBQ(src, c)
		MOVQ(maxBackSlot, left)
		CMPQ(c, left)
		CMOVQLT(c, left)
	}
	Label("back8")
	{
		CMPQ(left, U8(8))
		JB(LabelRef("back1"))
		MOVQ(Mem{Base: cand, Disp: -8}, diff)
		XORQ(Mem{Base: cur, Disp: -8}, diff)
		JNZ(LabelRef("backDiffer"))
		SUBQ(U8(8), cand)
		SUBQ(U8(8), cur)
		SUBQ(U8(8), left)
		JMP(LabelRef("back8"))
	}
	Label("backDiffer")
	{
		lastByte(diff)
		SUBQ(diff, cand)
		SUBQ(diff, cur)
		JMP(LabelRef("backDone"))
	}
	Label("back1")
	TESTQ(left, left)
	JZ(LabelRef("backDone"))
	Label("backByte")
	{
		b, c := GP64(), GP64()
		MOVBQZX(Mem{Base: cand, Disp: -1}, b)
		MOVBQZX(Mem{Base: cur, Disp: -1}, c)
		CMPQ(b, c)
		JNE(LabelRef("backDone"))
		DECQ(cand)
		DECQ(cur)
		DECQ(left)
		JNZ(LabelRef("backByte"))
	}
	Label("backDone")
	{
		Comment("backN = src + si - cur. Move cand and cur forward again.")
		MOVQ(siSlot, backN)
		ADDQ(src, backN)
		SUBQ(cur, backN)
		ADDQ(backN, cand)
		ADDQ(backN, cur)
		LEAQ(Mem{Base: ml, Index: backN, Scale: 1}, total)
		CMPQ(total, bestSlot)
		JBE(LabelRef("reject"))
	}
	Label("better")
	{
		MOVQ(total, bestSlot)
		MOVQ(backN, backSlot)
		off := GP64()
		MOVQ(cur, off)
		SUBQ(cand, off)
		MOVQ(off, offsetSlot)
		CMPQ(ml, maxLenSlot)
		JAE(LabelRef("found"))
		SUBQ(U8(3), total)
		SUBQ(maxBackSlot, total)
		JLE(LabelRef("reject"))
		MOVL(Mem{Base: cur, Index: total, Scale: 1}, tail.As32())
		LEAQ(Mem{Base: src, Index: total, Scale: 1}, srcEnd)
		JMP(LabelRef("reject"))
	}

	Label("found")
	Comment("Go on after the match, unless there is no more room or it ends too close to the end.")
	{
		q, v, w := GP64(), GP64(), GP64()
		MOVQ(seqSlot, q)
		MOVQ(siSlot, si)
		LEAQ(Mem{Base: si, Disp: 1}, from)
		SUBQ(backSlot, si)
		MOVL(si.As32(), Mem{Base: q})
		MOVQ(bestSlot, v)
		MOVL(v.As32(), Mem{Base: q, Disp: 4})
		ADDQ(v, si)
		MOVQ(offsetSlot, v)
		MOVL(v.As32(), Mem{Base: q, Disp: 8})
		ADDQ(U8(12), q)
		MOVQ(q, seqSlot)
		Load(Param("seqs"), v)
		SUBQ(v, q)
		Load(Param("room"), w)
		CMPQ(q, w)
		JAE(LabelRef("none"))
		Load(Param("sn"), w)
		CMPQ(si, w)
		JGE(LabelRef("none"))
		MOVQ(si, lowSlot)
		MOVL(U32(3), v.As32())
		MOVQ(v, bestSlot)
		XORQ(v, v)
		MOVQ(v, offsetSlot)
		if t.bits == 32 {
			Comment("from = max(from, si-65536).")
			LEAQ(Mem{Base: si, Disp: -(winMask + 1)}, v)
			CMPQ(from, v)
			CMOVQLT(v, from)
		}
		JMP(LabelRef("add"))
	}

	// This aligns the function to 64 bytes, so that where the linker puts it
	// does not move its loops across cache lines. At the end, after a return,
	// the padding moves no instructions and never executes.
	PCALIGN(U8(64))
}
