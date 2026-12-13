// Command decode generates the amd64 and arm64 block decoders from one source.
package main

import (
	. "github.com/honeycombio/avo/build"
	. "github.com/honeycombio/avo/operand"
	"github.com/honeycombio/avo/reg"
)

func main() {
	ConstraintExpr("gc,!noasm,!purego")
	TEXT("decodeBlock", NOSPLIT, "func(dst, src, dict []byte) int")
	// The locals do hold pointers during calls of memmove. But the arguments
	// keep what they point to alive, and memmove never grows the stack: only if
	// it faults can the stack move, and then it does not return here.
	NoLocalPointers()

	// d and s are the next bytes to write and read. Below dShort and sShort
	// there is room for any sequence the short path takes.
	args := AllocLocal(24) // of memmove, read from 0(SP)
	d, dst, dEnd, dShort := GP64(), GP64(), GP64(), GP64()
	s, sEnd, sShort := GP64(), GP64(), GP64()
	token, n, off, m, t := GP64(), GP64(), GP64(), GP64(), GP64()
	Load(Param("dst").Base(), dst)
	Load(Param("dst").Len(), dEnd)
	ADDQ(dst, dEnd)
	Load(Param("src").Base(), s)
	Load(Param("src").Len(), sEnd)
	TESTQ(sEnd, sEnd)
	JEQ(LabelRef("corrupt"))
	ADDQ(s, sEnd)
	MOVQ(dst, d)
	clampSub := func(end, short reg.GPVirtual, k uint32, l string) {
		XORQ(short, short)
		CMPQ(end, U32(k))
		JB(LabelRef(l))
		LEAQ(Mem{Base: end, Disp: -int(k)}, short)
		Label(l)
	}
	clampSub(dEnd, dShort, 32, "dstShort")
	clampSub(sEnd, sShort, 17, "srcShort")

	Label("loop")
	MOVBQZX(Mem{Base: s}, token)
	MOVQ(token, n)
	SHRQ(U8(4), n)
	CMPQ(token, U32(0xF0))
	JAE(LabelRef("litExt"))
	CMPQ(d, dShort)
	JAE(LabelRef("literals"))
	CMPQ(s, sShort)
	JAE(LabelRef("literals"))

	Comment("Short path: 16 bytes for at most 14 literals, then 18 for the match.")
	x := XMM()
	MOVOU(Mem{Base: s, Disp: 1}, x)
	MOVOU(x, Mem{Base: d})
	ADDQ(n, d)
	MOVWQZX(Mem{Base: s, Index: n, Scale: 1, Disp: 1}, off)
	LEAQ(Mem{Base: s, Index: n, Scale: 1, Disp: 3}, s)
	MOVQ(token, n)
	ANDQ(U8(15), n)
	CMPQ(n, U8(15))
	JEQ(LabelRef("matchLen"))
	CMPQ(off, U8(8))
	JB(LabelRef("matchLen"))
	MOVQ(d, m)
	SUBQ(off, m)
	JCS(LabelRef("matchLen"))
	CMPQ(m, dst)
	JB(LabelRef("matchLen"))
	Comment("In this order, so that offsets from 8 up can reuse earlier stores.")
	MOVQ(Mem{Base: m}, t)
	MOVQ(t, Mem{Base: d})
	MOVQ(Mem{Base: m, Disp: 8}, t)
	MOVQ(t, Mem{Base: d, Disp: 8})
	MOVWQZX(Mem{Base: m, Disp: 16}, t)
	MOVW(t.As16(), Mem{Base: d, Disp: 16})
	LEAQ(Mem{Base: d, Index: n, Scale: 1, Disp: 4}, d)
	JMP(LabelRef("loop"))

	// extLen adds the length bytes at s to n.
	extLen := func(l string) {
		if Target() == "amd64" {
			// Long matches spend much of their time here: straddling a 32-byte
			// boundary cost Zen 4 4-7% on 64KiB matches.
			PCALIGN(U8(32))
		}
		Label(l)
		CMPQ(s, sEnd)
		JAE(LabelRef("corrupt"))
		MOVBQZX(Mem{Base: s}, t)
		INCQ(s)
		ADDQ(t, n)
		CMPQ(t, U32(255))
		JEQ(LabelRef(l))
	}
	// copy32 copies to d from from, 32 bytes at a time, until d reaches end.
	copy32 := func(l string, from, end reg.GPVirtual) {
		x, y := XMM(), XMM()
		Label(l)
		MOVOU(Mem{Base: from}, x)
		MOVOU(Mem{Base: from, Disp: 16}, y)
		MOVOU(x, Mem{Base: d})
		MOVOU(y, Mem{Base: d, Disp: 16})
		ADDQ(U8(32), from)
		ADDQ(U8(32), d)
		CMPQ(d, end)
		JB(LabelRef(l))
	}
	// copyOnce copies 32 bytes to d from from.
	copyOnce := func(from reg.GPVirtual) {
		x, y := XMM(), XMM()
		MOVOU(Mem{Base: from}, x)
		MOVOU(Mem{Base: from, Disp: 16}, y)
		MOVOU(x, Mem{Base: d})
		MOVOU(y, Mem{Base: d, Disp: 16})
	}
	// copyFixed copies size bytes, a multiple of 32, from m to d, which may be
	// as little as 32 apart.
	copyFixed := func(size int) {
		for i := 0; i < size; i += 32 {
			x, y := XMM(), XMM()
			MOVOU(Mem{Base: m, Disp: i}, x)
			MOVOU(Mem{Base: m, Disp: i + 16}, y)
			MOVOU(x, Mem{Base: d, Disp: i})
			MOVOU(y, Mem{Base: d, Disp: i + 16})
		}
	}
	// copy64 copies to d from from, 64 bytes at a time, while that does not
	// pass end. It uses t.
	copy64 := func(l string, from, end reg.GPVirtual) {
		x := []reg.VecVirtual{XMM(), XMM(), XMM(), XMM()}
		MOVQ(end, t)
		SUBQ(d, t)
		Label(l)
		for i, x := range x {
			MOVOU(Mem{Base: from, Disp: 16 * i}, x)
		}
		for i, x := range x {
			MOVOU(x, Mem{Base: d, Disp: 16 * i})
		}
		ADDQ(U8(64), from)
		ADDQ(U8(64), d)
		SUBQ(U8(64), t)
		CMPQ(t, U8(64))
		JAE(LabelRef(l))
	}
	// copyEnd copies n >= 32 bytes to d from from, and no byte beyond: 32 at a
	// time, then the last 32. They must be at least 32 bytes apart. It uses t
	// and changes from.
	copyEnd := func(l string, from reg.GPVirtual) {
		lastFrom := GP64()
		LEAQ(Mem{Base: from, Index: n, Scale: 1, Disp: -32}, lastFrom)
		LEAQ(Mem{Base: d, Index: n, Scale: 1, Disp: -32}, t)
		Label(l)
		copyOnce(from)
		ADDQ(U8(32), from)
		ADDQ(U8(32), d)
		CMPQ(d, t)
		JB(LabelRef(l))
		MOVQ(t, d)
		copyOnce(lastFrom)
		ADDQ(U8(32), d)
	}
	// memmove copies n bytes to d from from, and keeps live and the registers
	// that every sequence needs.
	saved := []Mem{}
	for range 9 {
		saved = append(saved, AllocLocal(8))
	}
	memmove := func(from reg.GPVirtual, live ...reg.GPVirtual) {
		MOVQ(d, args.Offset(0))
		MOVQ(from, args.Offset(8))
		MOVQ(n, args.Offset(16))
		ADDQ(n, d)
		live = append(live, d, dst, dEnd, dShort, s, sEnd, sShort)
		for i, r := range live {
			MOVQ(r, saved[i])
		}
		if Target() == "amd64" {
			// avo takes RDI and R15, which the AVX2 loops write, for possible
			// arguments and would reserve them. NOP has no machine code.
			AMD64("NOP", nil, []Op{reg.RDI, reg.R15})
		}
		CALL(LabelRef("runtime·memmove(SB)"))
		for i, r := range live {
			MOVQ(saved[i], r)
		}
	}
	// copyExact copies n bytes to d from from, and no byte beyond. They must
	// be at least 16 bytes apart.
	copyExact := func(l string, from reg.GPVirtual) {
		x := XMM()
		Label(l)
		CMPQ(n, U8(16))
		JB(LabelRef(l + "8"))
		MOVOU(Mem{Base: from}, x)
		MOVOU(x, Mem{Base: d})
		ADDQ(U8(16), from)
		ADDQ(U8(16), d)
		SUBQ(U8(16), n)
		JMP(LabelRef(l))
		for _, w := range []struct {
			size  uint8
			at    string
			after string
			move  func(a, b Op)
		}{
			{8, "8", "4", func(a, b Op) { MOVQ(a, t); MOVQ(t, b) }},
			{4, "4", "2", func(a, b Op) { MOVL(a, t.As32()); MOVL(t.As32(), b) }},
			{2, "2", "1", func(a, b Op) { MOVWQZX(a, t); MOVW(t.As16(), b) }},
			{1, "1", "0", func(a, b Op) { MOVBQZX(a, t); MOVB(t.As8(), b) }},
		} {
			Label(l + w.at)
			TESTQ(U32(uint32(w.size)), n)
			JEQ(LabelRef(l + w.after))
			w.move(Mem{Base: from}, Mem{Base: d})
			ADDQ(U8(w.size), from)
			ADDQ(U8(w.size), d)
		}
		Label(l + "0")
	}

	Label("litExt")
	INCQ(s)
	extLen("litExtLoop")
	JMP(LabelRef("literalsChecked"))

	Label("literals")
	INCQ(s)
	Label("literalsChecked")
	end := GP64()
	Comment("Up to 48 literals, with room to copy 48 bytes.")
	CMPQ(n, U8(48))
	JA(LabelRef("literalsLong"))
	LEAQ(Mem{Base: d, Disp: 16}, t)
	CMPQ(t, dShort)
	JAE(LabelRef("literalsLong"))
	LEAQ(Mem{Base: s, Disp: 48}, t)
	CMPQ(t, sEnd)
	JA(LabelRef("literalsLong"))
	{
		x, y, z := XMM(), XMM(), XMM()
		MOVOU(Mem{Base: s}, x)
		MOVOU(Mem{Base: s, Disp: 16}, y)
		MOVOU(Mem{Base: s, Disp: 32}, z)
		MOVOU(x, Mem{Base: d})
		MOVOU(y, Mem{Base: d, Disp: 16})
		MOVOU(z, Mem{Base: d, Disp: 32})
	}
	ADDQ(n, s)
	ADDQ(n, d)
	JMP(LabelRef("match"))
	Label("literalsLong")
	MOVQ(dEnd, t)
	SUBQ(d, t)
	CMPQ(n, t)
	JA(LabelRef("corrupt"))
	MOVQ(sEnd, end)
	SUBQ(s, end)
	CMPQ(n, end)
	JA(LabelRef("corrupt"))
	CMPQ(n, U32(256))
	JAE(LabelRef("litCall"))
	CMPQ(n, U8(32))
	JBE(LabelRef("lit"))
	{
		from := GP64()
		MOVQ(s, from)
		ADDQ(n, s)
		copyEnd("litLoop", from)
	}
	JMP(LabelRef("match"))
	copyExact("lit", s)

	Label("match")
	MOVQ(token, n)
	ANDQ(U8(15), n)
	CMPQ(s, sEnd)
	JEQ(LabelRef("done"))
	MOVQ(sEnd, t)
	SUBQ(s, t)
	CMPQ(t, U8(2))
	JB(LabelRef("corrupt"))
	MOVWQZX(Mem{Base: s}, off)
	ADDQ(U8(2), s)

	Label("matchLen")
	TESTQ(off, off)
	JEQ(LabelRef("corrupt"))
	CMPQ(n, U8(15))
	JNE(LabelRef("matchCheck"))
	extLen("matchExtLoop")
	Label("matchCheck")
	ADDQ(U8(4), n)
	Comment("Up to 32 bytes from at least 32 back, with room to copy 32.")
	CMPQ(n, U8(32))
	JA(LabelRef("matchLong"))
	CMPQ(off, U8(32))
	JB(LabelRef("matchLong"))
	CMPQ(d, dShort)
	JAE(LabelRef("matchLong"))
	MOVQ(d, m)
	SUBQ(dst, m)
	CMPQ(m, off)
	JB(LabelRef("matchLong"))
	MOVQ(d, m)
	SUBQ(off, m)
	copyOnce(m)
	ADDQ(n, d)
	JMP(LabelRef("next"))
	Label("matchLong")
	MOVQ(dEnd, t)
	SUBQ(d, t)
	CMPQ(n, t)
	JA(LabelRef("corrupt"))
	MOVQ(d, m)
	SUBQ(dst, m)
	CMPQ(m, off)
	JB(LabelRef("dict"))
	MOVQ(d, m)
	SUBQ(off, m)

	Label("copyMatch")
	Comment("Medium matches that do not overlap closely.")
	CMPQ(off, U8(32))
	JB(LabelRef("matchOther"))
	CMPQ(n, U8(192))
	JAE(LabelRef("matchOther"))
	CMPQ(n, U8(32))
	JB(LabelRef("matchOther"))
	copyEnd("matchLoop", m)
	JMP(LabelRef("next"))

	Label("matchOther")
	Comment("t is the room for the match and what follows; the copy may write 32 bytes past its end.")
	tail := AllocLocal(8)
	MOVQ(U32(0), tail)
	LEAQ(Mem{Base: d, Index: n, Scale: 1}, end)
	SUBQ(n, t)
	CMPQ(t, U8(32))
	JAE(LabelRef("wild"))
	Comment("Copy the last 32 bytes of a long match on their own, the others as below.")
	CMPQ(n, U8(96))
	JB(LabelRef("exact"))
	SUBQ(U8(32), end)
	MOVQ(U32(32), tail)

	Label("wild")
	dist := GP64()
	Comment("Runs with a period of 1, 2, 4 or 8 bytes: store 16 bytes of it at a time.")
	CMPQ(off, U8(8))
	JA(LabelRef("noSplat"))
	LEAQ(Mem{Base: off, Disp: -1}, t)
	TESTQ(off, t)
	JNE(LabelRef("noSplat"))
	pat := GP64()
	tile := []reg.VecVirtual{XMM(), XMM(), XMM(), XMM()}
	CMPQ(off, U8(2))
	JA(LabelRef("splat4"))
	JEQ(LabelRef("splat2"))
	MOVBQZX(Mem{Base: m}, pat)
	MOVQ(U64(0x0101010101010101), t)
	IMULQ(t, pat)
	JMP(LabelRef("splat"))
	Label("splat2")
	MOVWQZX(Mem{Base: m}, pat)
	MOVQ(U64(0x0001000100010001), t)
	IMULQ(t, pat)
	JMP(LabelRef("splat"))
	Label("splat4")
	CMPQ(off, U8(8))
	JEQ(LabelRef("splat8"))
	MOVL(Mem{Base: m}, pat.As32())
	MOVQ(pat, t)
	SHLQ(U8(32), t)
	ORQ(t, pat)
	JMP(LabelRef("splat"))
	Label("splat8")
	MOVQ(Mem{Base: m}, pat)
	Label("splat")
	if Target() == "arm64" {
		for _, x := range tile {
			ARM64("VDUP %0, %1.D2", []Op{pat}, []Op{x})
		}
	} else {
		MOVQ(pat, tile[0])
		PUNPCKLQDQ(tile[0], tile[0])
		for _, x := range tile[1:] {
			MOVOU(tile[0], x)
		}
	}
	MOVQ(U32(64), dist)
	JMP(LabelRef("tile"))
	Label("noSplat")
	MOVQ(off, dist)
	CMPQ(off, U8(32))
	JAE(LabelRef("far"))
	CMPQ(off, U8(8))
	JAE(LabelRef("double"))
	Comment("Write 8 bytes, then use a multiple of the offset that is at least 8.")
	for i := 0; i < 8; i++ {
		MOVBQZX(Mem{Base: m, Disp: i}, t)
		MOVB(t.As8(), Mem{Base: d, Disp: i})
	}
	ADDQ(U8(8), d)
	Label("multiple")
	CMPQ(dist, U8(8))
	JAE(LabelRef("multipleDone"))
	ADDQ(off, dist)
	JMP(LabelRef("multiple"))
	Label("multipleDone")
	MOVQ(d, m)
	SUBQ(dist, m)
	CMPQ(d, end)
	JAE(LabelRef("wildDone"))

	Label("double")
	base := GP64()
	MOVQ(dist, base)
	Label("doubleLoop")
	Comment("Copying dist bytes from m to m+dist doubles the distance at which the output repeats.")
	CMPQ(dist, U8(16))
	JAE(LabelRef("double16"))
	MOVQ(Mem{Base: m}, t)
	MOVQ(t, Mem{Base: d})
	MOVQ(Mem{Base: m, Disp: 8}, t)
	MOVQ(t, Mem{Base: d, Disp: 8})
	ADDQ(dist, d)
	ADDQ(dist, dist)
	CMPQ(d, end)
	JAE(LabelRef("wildDone"))
	CMPQ(dist, U8(16))
	JB(LabelRef("doubleLoop"))
	Label("double16")
	MOVOU(Mem{Base: m}, x)
	MOVOU(x, Mem{Base: d})
	MOVOU(Mem{Base: m, Disp: 16}, x)
	MOVOU(x, Mem{Base: d, Disp: 16})
	ADDQ(dist, d)
	ADDQ(dist, dist)
	CMPQ(d, end)
	JAE(LabelRef("wildDone"))
	CMPQ(dist, U8(32))
	JB(LabelRef("double16"))
	MOVQ(end, t)
	SUBQ(d, t)
	CMPQ(t, U8(128))
	JB(LabelRef("farLoop"))
	Comment("Double once more, then store 64 bytes of the pattern at a time from registers.")
	copyFixed(64)
	ADDQ(dist, d)
	for i, x := range tile {
		MOVOU(Mem{Base: m, Disp: 16 * i}, x)
	}
	Comment("Step by the largest multiple of the offset up to 64, or by 48, which takes three stores.")
	CMPQ(dist, U8(32))
	JNE(LabelRef("tileStep"))
	ADDQ(dist, dist)
	JMP(LabelRef("tile"))
	Label("tileStep")
	CMPQ(dist, U8(48))
	JEQ(LabelRef("tile"))
	LEAQ(Mem{Base: dist, Index: base, Scale: 1}, t)
	CMPQ(t, U8(64))
	JA(LabelRef("tile"))
	MOVQ(t, dist)
	JMP(LabelRef("tileStep"))

	Label("tile")
	Comment("dist is the step: a multiple of the offset from 33 to 64.")
	LEAQ(Mem{Base: end, Disp: -32}, t)
	CMPQ(dist, U8(48))
	JEQ(LabelRef("tileCheck48"))
	JMP(LabelRef("tileCheck"))
	if Target() == "amd64" {
		PCALIGN(U8(32))
	}
	Label("tileLoop")
	for i, x := range tile {
		MOVOU(x, Mem{Base: d, Disp: 16 * i})
	}
	ADDQ(dist, d)
	Label("tileCheck")
	CMPQ(d, t)
	JBE(LabelRef("tileLoop"))
	Label("tileEnd")
	CMPQ(d, end)
	JAE(LabelRef("wildDone"))
	MOVOU(tile[0], Mem{Base: d})
	MOVOU(tile[1], Mem{Base: d, Disp: 16})
	JMP(LabelRef("wildDone"))

	Comment("A fourth store here would only repeat the next first one, which is slow.")
	Label("tileLoop48")
	for i, x := range tile[:3] {
		MOVOU(x, Mem{Base: d, Disp: 16 * i})
	}
	ADDQ(dist, d)
	Label("tileCheck48")
	CMPQ(d, t)
	JBE(LabelRef("tileLoop48"))
	JMP(LabelRef("tileEnd"))

	Label("far")
	MOVQ(end, t)
	SUBQ(d, t)
	Comment("Double short distances twice, so that loads stay clear of recent stores.")
	CMPQ(dist, U8(64))
	JAE(LabelRef("farLong"))
	CMPQ(t, U32(192))
	JB(LabelRef("farLoop"))
	copyFixed(64)
	ADDQ(dist, d)
	ADDQ(dist, dist)
	copyFixed(128)
	ADDQ(dist, d)
	ADDQ(dist, dist)
	MOVQ(end, t)
	SUBQ(d, t)
	Label("farLong")
	CMPQ(t, U32(1024))
	JB(LabelRef("farLoop"))
	CMPQ(dist, U32(512))
	JAE(LabelRef("farSetup64"))
	Comment("Copy 512 bytes, then use a multiple of the distance that is at least 512, so that loads do not wait for recent stores.")
	{
		stop := GP64()
		LEAQ(Mem{Base: d, Disp: 512}, stop)
		copy32("farStart", m, stop)
	}
	MOVQ(dist, t)
	Label("farMultiple")
	ADDQ(t, dist)
	CMPQ(dist, U32(512))
	JB(LabelRef("farMultiple"))
	MOVQ(d, m)
	SUBQ(dist, m)
	Label("farSetup64")
	if Target() == "amd64" {
		// With -dynlink, the assembler loads the address of a global into R15.
		AMD64("CMPB ·hasAVX2(SB), $0", nil, []Op{reg.R15})
		JNE(LabelRef("farAVX2"))
	}
	copy64("farLoop64", m, end)
	if Target() == "amd64" {
		Label("farTail")
	}
	copy32("farLoop", m, end)

	Label("wildDone")
	MOVQ(end, d)
	MOVQ(tail, n)
	TESTQ(n, n)
	JEQ(LabelRef("next"))
	Comment("Copy them from a multiple of the offset back, at least 32. At least 64 bytes precede them.")
	Label("tailMultiple")
	CMPQ(off, U8(32))
	JAE(LabelRef("tailCopy"))
	ADDQ(off, off)
	JMP(LabelRef("tailMultiple"))
	Label("tailCopy")
	MOVQ(d, m)
	SUBQ(off, m)
	copyOnce(m)
	ADDQ(U8(32), d)
	JMP(LabelRef("next"))

	Label("exact")
	CMPQ(off, U8(16))
	JAE(LabelRef("exact16"))
	Label("bytes")
	MOVBQZX(Mem{Base: m}, t)
	MOVB(t.As8(), Mem{Base: d})
	INCQ(m)
	INCQ(d)
	DECQ(n)
	JNE(LabelRef("bytes"))
	JMP(LabelRef("next"))
	copyExact("exact16", m)

	Label("next")
	CMPQ(s, sEnd)
	JB(LabelRef("loop"))

	Label("done")
	SUBQ(dst, d)
	Store(d, ReturnIndex(0))
	RET()

	Label("corrupt")
	MOVQ(I32(-1), t)
	Store(t, ReturnIndex(0))
	RET()

	Label("litCall")
	MOVQ(s, m)
	ADDQ(n, s)
	memmove(m, token)
	JMP(LabelRef("match"))

	Label("dict")
	Comment("The first off-m bytes of the match are the last ones of dict, then it continues at dst.")
	inDict, rest := GP64(), GP64()
	MOVQ(off, inDict)
	SUBQ(m, inDict)
	Load(Param("dict").Len(), t)
	CMPQ(inDict, t)
	JA(LabelRef("corrupt"))
	Load(Param("dict").Base(), m)
	ADDQ(t, m)
	SUBQ(inDict, m)
	XORQ(rest, rest)
	CMPQ(n, inDict)
	JBE(LabelRef("dictCopy"))
	MOVQ(n, rest)
	SUBQ(inDict, rest)
	MOVQ(inDict, n)
	Label("dictCopy")
	CMPQ(n, U8(32))
	JB(LabelRef("dictShort"))
	CMPQ(n, U32(256))
	JAE(LabelRef("dictCall"))
	copyEnd("dictLoop", m)
	JMP(LabelRef("dictDone"))
	Label("dictCall")
	memmove(m, rest)
	JMP(LabelRef("dictDone"))
	copyExact("dictShort", m)
	Label("dictDone")
	MOVQ(rest, n)
	TESTQ(n, n)
	JEQ(LabelRef("next"))
	MOVQ(dst, m)
	MOVQ(d, off)
	SUBQ(dst, off)
	MOVQ(dEnd, t)
	SUBQ(d, t)
	JMP(LabelRef("copyMatch"))

	if Target() == "amd64" {
		Comment("Copy 64 bytes at a time from m to d while that does not pass end.")
		Label("farAVX2")
		to := reg.RDI // which the encoding of PREFETCHW below names
		MOVQ(d, to)
		MOVQ(end, t)
		SUBQ(d, t)
		Comment("Intel's Golden Cove-class cores store faster than they prefetch lines for",
			"ownership. Long copies, which leave L1d, do that 512 bytes ahead if the CPU can.")
		CMPQ(t, U32(48<<10))
		JB(LabelRef("farLoopAVX2"))
		AMD64("CMPB ·hasPrefetchW(SB), $0", nil, []Op{reg.R15})
		JNE(LabelRef("farLoopPrefetchW"))
		for _, l := range []string{"farLoopAVX2", "farLoopPrefetchW"} {
			// A loop that straddles a 64-byte fetch window was 20% slower on
			// Sapphire Rapids. The padding runs at most once per copy.
			PCALIGN(U8(64))
			Label(l)
			if l == "farLoopPrefetchW" {
				// PREFETCHW 512(DI), which the Go assembler does not know.
				AMD64("BYTE $0x0f; BYTE $0x0d; BYTE $0x8f; LONG $512", []Op{to}, nil)
			}
			x, y := YMM(), YMM()
			VMOVDQU(Mem{Base: m}, x)
			VMOVDQU(Mem{Base: m, Disp: 32}, y)
			VMOVDQU(x, Mem{Base: to})
			VMOVDQU(y, Mem{Base: to, Disp: 32})
			ADDQ(U8(64), m)
			ADDQ(U8(64), to)
			SUBQ(U8(64), t)
			CMPQ(t, U8(64))
			JAE(LabelRef(l))
			VZEROUPPER()
			MOVQ(to, d)
			JMP(LabelRef("farTail"))
		}
	}

	// Align the function; see compressBlockCore.
	PCALIGN(U8(64))
	Generate()
}
