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

	seqs    = 64 // hcSeqs
	seqSize = 12 // unsafe.Sizeof(hcSeq{})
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

// genNext emits nextGo. State that the chain walk does not use is kept in
// stack slots, which arm64 promotes to registers.
func (t table) genNext() {
	TEXT(fmt.Sprintf("hcNext%d", t.bits), NOSPLIT,
		fmt.Sprintf("func(src *byte, hash, chain *[65536]uint%d, seqs *[64][3]uint32, from, si, anchor, sn, depth, runAt int) (size, pos int)", t.bits))
	Doc(fmt.Sprintf("hcNext%d is nextGo for %d-bit tables, but returns the size of the matches found.", t.bits, t.bits))

	hashSlot, siSlot, anchorSlot, snSlot := AllocLocal(8), AllocLocal(8), AllocLocal(8), AllocLocal(8)
	depthSlot, offsetSlot, maxLenSlot, seqSlot := AllocLocal(8), AllocLocal(8), AllocLocal(8), AllocLocal(8)

	src, hashT, chain, si := GP64(), GP64(), GP64(), GP64()
	Load(Param("src"), src)
	Load(Param("hash"), hashT)
	Load(Param("chain"), chain)
	Load(Param("si"), si)
	MOVQ(hashT, hashSlot)
	for _, p := range []struct {
		name string
		slot Mem
	}{{"anchor", anchorSlot}, {"sn", snSlot}, {"depth", depthSlot}, {"seqs", seqSlot}} {
		r := GP64()
		Load(Param(p.name), r)
		MOVQ(r, p.slot)
	}
	CMPQ(si, snSlot)
	JGE(LabelRef("end"))

	from := GP64()
	Load(Param("from"), from)
	Label("index")
	CMPQ(from, si)
	JGE(LabelRef("search"))
	{
		MOVQ(hashSlot, hashT)
		mul := GP64()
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
		MOVQ(hashSlot, ht)
		MOVL(U32(prime), mul.As32())
		MOVL(Mem{Base: src, Index: si, Scale: 1}, tail.As32())
		hash(tail, mul, h)
		t.load(ht, h, cand)
		Comment("A position with a candidate that starts with 4 equal bytes may start a run.")
		TESTQ(cand, cand)
		JZ(LabelRef("add"))
		rot := GP64()
		MOVL(tail.As32(), rot.As32())
		ROLL(U8(8), rot.As32())
		CMPL(rot.As32(), tail.As32())
		JEQ(LabelRef("run"))
		Label("add")
		t.store(si, ht, h)
		t.store(cand, chain, t.slot(si))
	}
	MOVQ(si, siSlot)
	TESTQ(cand, cand)
	JZ(LabelRef("miss"))
	var low reg.GPVirtual
	if t.bits == 32 {
		Comment("Candidates must be above low = max(si-65536, 0).")
		low = GP64()
		zero := GP64()
		XORQ(zero, zero)
		MOVQ(si, low)
		SUBQ(U32(winMask+1), low)
		CMOVQLT(zero, low)
		CMPQ(cand, low)
		JBE(LabelRef("miss"))
	}

	Comment("maxLen = (sn - si + 7) &^ 7.")
	{
		m := GP64()
		MOVQ(snSlot, m)
		SUBQ(si, m)
		ADDQ(U8(7), m)
		ANDQ(I8(-8), m)
		MOVQ(m, maxLenSlot)
	}

	// The walk is bound by the dependent chain loads, so each iteration
	// starts the next one first. A candidate can only improve on the match
	// if it has the 4 bytes that end at the current match length, tail, so
	// one compare rejects most. They are at cand+srcEnd in the candidate.
	tries, cur, srcEnd, mLen, next := GP64(), GP64(), GP64(), GP64(), GP64()
	MOVQ(depthSlot, tries)
	LEAQ(Mem{Base: src, Index: si, Scale: 1}, cur)
	MOVQ(src, srcEnd)
	XORQ(mLen, mLen)

	Label("walk")
	t.load(chain, t.slot(cand), next)
	CMPL(tail.As32(), Mem{Base: srcEnd, Index: cand, Scale: 1})
	JEQ(LabelRef("compare"))
	Label("reject")
	MOVQ(next, cand)
	DECQ(tries)
	JZ(LabelRef("walked"))
	if t.bits == 16 {
		TESTQ(cand, cand)
		JNZ(LabelRef("walk"))
	} else {
		CMPQ(cand, low)
		JA(LabelRef("walk"))
	}

	Label("walked")
	TESTQ(mLen, mLen)
	JNZ(LabelRef("found"))

	Label("miss")
	Comment("si += 1 + (si-anchor)>>7.")
	skip := GP64()
	MOVQ(siSlot, si)
	MOVQ(si, skip)
	SUBQ(anchorSlot, skip)
	SHRQ(U8(7), skip)
	LEAQ(Mem{Base: si, Index: skip, Scale: 1, Disp: 1}, si)
	CMPQ(si, snSlot)
	JL(LabelRef("search"))

	Label("end")
	size, first := GP64(), GP64()
	Load(Param("seqs"), first)
	MOVQ(seqSlot, size)
	SUBQ(first, size)
	Store(size, Return("size"))
	Store(si, Return("pos"))
	RET()

	Label("run")
	runAt := GP64()
	Load(Param("runAt"), runAt)
	CMPQ(si, runAt)
	JEQ(LabelRef("add"))
	if t.bits == 32 {
		Comment("Out of the window, so not a candidate.")
		d := GP64()
		MOVQ(si, d)
		SUBQ(cand, d)
		CMPQ(d, U32(winMask+1))
		JGE(LabelRef("add"))
	}
	JMP(LabelRef("end"))

	Label("compare")
	ml, diff := GP64(), GP64()
	ADDQ(src, cand)
	XORQ(ml, ml)
	Label("compare8")
	MOVQ(Mem{Base: cand, Index: ml, Scale: 1}, diff)
	XORQ(Mem{Base: cur, Index: ml, Scale: 1}, diff)
	JNZ(LabelRef("differ"))
	ADDQ(U8(8), ml)
	CMPQ(ml, maxLenSlot)
	JB(LabelRef("compare8"))

	Comment("No other candidate can be longer.")
	MOVQ(ml, mLen)
	full := GP64()
	MOVQ(cur, full)
	SUBQ(cand, full)
	MOVQ(full, offsetSlot)

	Label("found")
	seq, off, end := GP64(), GP64(), GP64()
	MOVQ(seqSlot, seq)
	MOVQ(offsetSlot, off)
	MOVQ(siSlot, from)
	MOVL(from.As32(), Mem{Base: seq})
	MOVL(mLen.As32(), Mem{Base: seq, Disp: 4})
	MOVL(off.As32(), Mem{Base: seq, Disp: 8})
	ADDQ(U8(seqSize), seq)
	MOVQ(seq, seqSlot)
	LEAQ(Mem{Base: from, Index: mLen, Scale: 1}, si)
	MOVQ(si, anchorSlot)
	INCQ(from)
	if t.bits == 32 {
		Comment("from = max(from, si-65536): the rest is out of the window.")
		w := GP64()
		MOVQ(si, w)
		SUBQ(U32(winMask+1), w)
		CMPQ(w, from)
		CMOVQGT(w, from)
	}
	Load(Param("seqs"), end)
	ADDQ(U32(seqs*seqSize), end)
	CMPQ(seq, end)
	JEQ(LabelRef("end"))
	CMPQ(si, snSlot)
	JL(LabelRef("index"))
	JMP(LabelRef("end"))

	Label("differ")
	if Target() == "arm64" {
		// BSFQ also keeps its destination if the source is zero, which takes
		// two more instructions on arm64. The source is never zero here.
		ARM64("RBIT %0, %1; CLZ %1, %1", []Op{diff}, []Op{diff})
	} else {
		BSFQ(diff, diff)
	}
	SHRQ(U8(3), diff)
	ADDQ(diff, ml)
	CMPQ(ml, mLen)
	JBE(LabelRef("reject"))
	MOVQ(ml, mLen)
	offset := GP64()
	MOVQ(cur, offset)
	SUBQ(cand, offset)
	MOVQ(offset, offsetSlot)
	MOVL(Mem{Base: cur, Index: ml, Scale: 1, Disp: -3}, tail.As32())
	LEAQ(Mem{Base: src, Index: ml, Scale: 1, Disp: -3}, srcEnd)
	JMP(LabelRef("reject"))

	// This aligns the function to 64 bytes, so that where the linker puts it
	// does not move its loops across cache lines. At the end, after a jump,
	// the padding moves no instructions and never executes.
	PCALIGN(U8(64))
}
