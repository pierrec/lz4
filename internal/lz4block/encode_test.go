package lz4block

import (
	"bytes"
	"fmt"
	"math/rand"
	"slices"
	"testing"
)

// lines returns n bytes with many short matches.
func lines(n int) []byte {
	b := make([]byte, 0, n+16)
	for i := 0; len(b) < n; i++ {
		b = fmt.Appendf(b, "line %d\n", i*i)
	}
	return b[:n]
}

// TestCompressBlockDifferential verifies that compressBlockCore (assembly on
// amd64/arm64) produces bit-for-bit identical output, return values, and bounds
// behavior to compressBlockCoreGo across edge cases, tight dst buffers, and
// guard-page-terminated src/dst buffers.
func TestCompressBlockDifferential(t *testing.T) {
	rng := rand.New(rand.NewSource(42))

	makeRandom := func(n int) []byte {
		b := make([]byte, n)
		rng.Read(b)
		return b
	}
	makeJSON := func(n int) []byte {
		rec := []byte(`{"did":"did:plc:ewvi7nxzyoun6zhxrhs64oiz","time_us":1725911162329308,"kind":"commit","commit":{"rev":"3l3qo2vutsw2b","operation":"create","collection":"app.bsky.feed.post","rkey":"3l3qo2vuqsw2b","record":{"$type":"app.bsky.feed.post","createdAt":"2024-09-09T19:46:02.102Z","text":"hello world from bluesky firehose test payload"}}}` + "\n")
		out := make([]byte, 0, n)
		for len(out) < n {
			out = append(out, rec...)
		}
		return out[:n]
	}

	cases := []struct {
		name string
		src  []byte
	}{
		{"empty", nil},
		{"len1", []byte("a")},
		{"len13", bytes.Repeat([]byte("a"), 13)},
		{"len14_mfLimit", bytes.Repeat([]byte("a"), 14)},
		{"len15_repeat", bytes.Repeat([]byte("a"), 15)},
		{"len16_repeat", bytes.Repeat([]byte("a"), 16)},
		{"len17_match3_tail", append(bytes.Repeat([]byte("x"), 10), []byte("yyyyyzz")...)},
		{"len32_repeat_ab", bytes.Repeat([]byte("ab"), 16)},
		{"len256_zeros", make([]byte, 256)},
		{"len1024_pattern", bytes.Repeat([]byte("0123456789abcdef"), 64)},
		{"len4096_json", makeJSON(4096)},
		{"len65535_json", makeJSON(65535)},
		{"len65536_json", makeJSON(65536)},
		{"len65537_json", makeJSON(65537)},
		{"len131072_json", makeJSON(131072)},
		{"len131072_zeros", make([]byte, 131072)},
		{"len65536_random", makeRandom(65536)},
		{"len131072_random", makeRandom(131072)},
		{"len262143_lines", lines(262143)},
		{"len262144_lines", lines(262144)},
		{"len262144_zeros", make([]byte, 262144)},
		{"len262144_random", makeRandom(262144)},
		{"len300000_lines_random_lines", append(append(lines(100000), makeRandom(100000)...), lines(100000)...)},
		{"len512_overlap1", bytes.Repeat([]byte("A"), 512)},
		{"len512_overlap2", bytes.Repeat([]byte("AB"), 256)},
		{"len512_overlap3", bytes.Repeat([]byte("ABC"), 171)[:512]},
		{"long_lit_run_300", append(makeRandom(300), bytes.Repeat([]byte("MATCHME!"), 20)...)},
		{"long_lit_run_600", append(makeRandom(600), bytes.Repeat([]byte("MATCHME!"), 40)...)},
		{"long_match_run_700", append([]byte("PREFIX"), bytes.Repeat([]byte("Z"), 700)...)},
	}

	var cAsm, cGo Compressor

	check := func(t *testing.T, name string, src []byte, dstLen int) {
		t.Helper()
		dstAsm := make([]byte, dstLen)
		dstGo := make([]byte, dstLen)

		cAsm.reset()
		cGo.reset()
		diAsm, anchorAsm := compressBlockCore(dstAsm, src, &cAsm.table, &cAsm.inUse)
		diGo, anchorGo := compressBlockCoreGo(dstGo, src, &cGo.table, &cGo.inUse)

		if diAsm != diGo || anchorAsm != anchorGo {
			t.Fatalf("%s (dstLen=%d): asm=(%d,%d) != go=(%d,%d)", name, dstLen, diAsm, anchorAsm, diGo, anchorGo)
		}
		if diAsm > 0 && !bytes.Equal(dstAsm[:diAsm], dstGo[:diGo]) {
			t.Fatalf("%s (dstLen=%d): output bytes differ (di=%d)", name, dstLen, diAsm)
		}
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			bound := CompressBlockBound(len(tc.src))
			check(t, tc.name, tc.src, bound)

			// Round-trip through full CompressBlock + UncompressBlock.
			fullDst := make([]byte, bound)
			n, err := cAsm.CompressBlock(tc.src, fullDst)
			if err != nil {
				t.Fatalf("CompressBlock: %v", err)
			}
			if n == 0 {
				t.Fatalf("CompressBlock returned n=0 with bound dst")
			}
			dec := make([]byte, len(tc.src))
			dn, err := UncompressBlock(fullDst[:n], dec, nil)
			if err != nil {
				t.Fatalf("UncompressBlock: %v", err)
			}
			if dn != len(tc.src) || !bytes.Equal(dec[:dn], tc.src) {
				t.Fatalf("round-trip mismatch: got %d bytes, want %d", dn, len(tc.src))
			}

			// Tight dst lengths around 0, n/2, n-1, n, n+1, len(src).
			tightLens := []int{0, 1, 2, 3, 15, 16, n / 2, n - 16, n - 2, n - 1, n, n + 1}
			for _, dl := range tightLens {
				if dl < 0 || dl > bound {
					continue
				}
				check(t, tc.name, tc.src, dl)
			}

			// Guard-page-terminated src and dst (zero OOB read/write check).
			if len(tc.src) > 0 && len(tc.src) <= 300000 {
				gSrc := guardedTail(t, len(tc.src))
				copy(gSrc, tc.src)
				gDst := guardedTail(t, n)
				cAsm.reset()
				di, anchor := compressBlockCore(gDst, gSrc, &cAsm.table, &cAsm.inUse)
				if di < 0 && n >= bound {
					t.Fatalf("guardedTail unexpected short_buf: di=%d anchor=%d", di, anchor)
				}
				// Also test guarded dst with tight length n-1 if n > 0.
				if n > 0 {
					gDstTight := guardedTail(t, n-1)
					cAsm.reset()
					_, _ = compressBlockCore(gDstTight, gSrc, &cAsm.table, &cAsm.inUse)
				}
			}
		})
	}
}

// FuzzCompressBlockDifferential fuzzes compressBlockCore against
// compressBlockCoreGo and verifies UncompressBlock round-trip on arbitrary
// inputs and destination sizes.
func FuzzCompressBlockDifferential(f *testing.F) {
	f.Add([]byte(""), uint32(16))
	f.Add([]byte("a"), uint32(16))
	f.Add(bytes.Repeat([]byte("a"), 15), uint32(32))
	f.Add(bytes.Repeat([]byte("a"), 300), uint32(64))
	f.Add(bytes.Repeat([]byte("ab"), 300), uint32(100))
	f.Add(bytes.Repeat([]byte("abcdefgh"), 100), uint32(128))
	f.Add(bytes.Repeat([]byte(`{"did":"did:plc:test","text":"hello world"}`), 50), uint32(512))
	for _, b := range corpusFiles(f, "../../fuzz/corpus", 64<<10) {
		f.Add(b, uint32(CompressBlockBound(len(b))))
		f.Add(b, uint32(len(b)/2))
	}

	// The start of a large block that compresses, then zeros to keep it quick.
	prefix := append(lines(8<<10), make([]byte, 248<<10)...)

	var cAsm, cGo Compressor
	prefixLen, _ := compressBlockCoreGo(make([]byte, len(prefix)), prefix, &cGo.table, &cGo.inUse)
	f.Fuzz(func(t *testing.T, src []byte, dstLen uint32) {
		bound := CompressBlockBound(len(src))
		if int(dstLen) > bound {
			dstLen = uint32(bound)
		}

		// 1. Differential check at fuzzed dstLen (including tight/short dst),
		// alone and at the end of a large block, which is compressed without inUse.
		large := append(prefix[:len(prefix):len(prefix)], src...)
		for _, in := range []struct {
			src    []byte
			dstLen int
		}{{src, int(dstLen)}, {large, prefixLen + int(dstLen)}} {
			dstAsm := make([]byte, in.dstLen)
			dstGo := make([]byte, in.dstLen)
			cAsm.reset()
			cGo.reset()
			diAsm, anchorAsm := compressBlockCore(dstAsm, in.src, &cAsm.table, &cAsm.inUse)
			diGo, anchorGo := compressBlockCoreGo(dstGo, in.src, &cGo.table, &cGo.inUse)
			if diAsm != diGo || anchorAsm != anchorGo {
				t.Fatalf("len(src)=%d dstLen=%d: asm=(%d,%d) != go=(%d,%d)", len(in.src), in.dstLen, diAsm, anchorAsm, diGo, anchorGo)
			}
			if diAsm > 0 && !bytes.Equal(dstAsm[:diAsm], dstGo[:diGo]) {
				t.Fatalf("len(src)=%d dstLen=%d: output bytes differ", len(in.src), in.dstLen)
			}
		}

		// 2. Full round-trip with bound dst.
		fullDst := make([]byte, bound)
		n, err := cAsm.CompressBlock(src, fullDst)
		if err != nil {
			t.Fatalf("CompressBlock: %v", err)
		}
		if n == 0 {
			t.Fatal("CompressBlock returned n=0 with bound dst")
		}
		dec := make([]byte, len(src))
		dn, err := UncompressBlock(fullDst[:n], dec, nil)
		if err != nil {
			t.Fatalf("UncompressBlock: %v", err)
		}
		if dn != len(src) || !bytes.Equal(dec[:dn], src) {
			t.Fatalf("round-trip mismatch: got %d want %d", dn, len(src))
		}
	})
}

// checkHCNext searches src[start:] with next (assembly on amd64 and arm64)
// and with nextGo in step, and checks that they return the same and leave the
// same tables. It asks for room matches at a time. With room for one, it then
// looks for a longer match near the end of each one, as compressBlockHC does.
// The first call adds src[:start], as a dictionary, if that is no more than
// the window. src must end at an inaccessible page to catch reads past its
// end.
func checkHCNext[T hcPosition](t *testing.T, src []byte, start, depth, room int) {
	t.Helper()
	asm, ref := new(hcTables[T]), new(hcTables[T])
	sn := len(src) - mfLimit
	from, si, low, longest := 0, start, start, minMatch-1
	seqs, want := make([]hcSeq, room+1), make([]hcSeq, room+1)
	for si < sn {
		seqs[room] = hcSeq{-1, -1, -1} // must stay
		want[room] = seqs[room]
		n, next := asm.next(src, seqs[:room], from, si, low, sn, longest, depth)
		m, searched := ref.nextGo(src, want[:room], max(from, si-winSize), si, low, sn, longest, depth)
		if n != m || next != searched+1 || !slices.Equal(seqs, want) {
			t.Fatalf("len(src)=%d depth=%d room=%d from=%d si=%d low=%d longest=%d: next=%v, %d, nextGo=%v, %d",
				len(src), depth, room, from, si, low, longest, seqs[:n], next, want[:m], searched+1)
		}
		from = next
		var last hcSeq
		for _, m := range seqs[:n] {
			p, l, o := int(m.pos), int(m.mLen), int(m.offset)
			if p < low || l <= longest || o < 1 || o >= winSize || o > p || !bytes.Equal(src[p:p+l], src[p-o:p-o+l]) {
				t.Fatalf("len(src)=%d low=%d longest=%d: bad match %v", len(src), low, longest, m)
			}
			last, si, low = m, p+l, p+l
		}
		switch {
		case room == 1 && n == 1:
			si, low, longest = si-2, int(last.pos), int(last.mLen)
		case longest >= minMatch:
			// Search after the match.
			si, low, longest = low+longest, low+longest, minMatch-1
		case n < room:
			si = sn
		}
	}
	if *asm != *ref {
		t.Fatalf("len(src)=%d depth=%d room=%d: tables differ", len(src), depth, room)
	}
}

func TestHCNextDifferential(t *testing.T) {
	rng := rand.New(rand.NewSource(42))
	inputs := compressionInputs()
	// Larger than the window: copies at offsets around its size, short
	// alphabets with long chains, and runs.
	far := make([]byte, 3*winSize)
	rng.Read(far[:winSize+100])
	for i := winSize + 100; i < len(far); {
		i += copy(far[i:], far[i-winSize+rng.Intn(8)-4:][:4+rng.Intn(40)])
	}
	// The second half is searched with the first as a dictionary. Start it
	// with runs whose candidates are just out of the window (z) and just in
	// it (y), and little else that could hash to the same entries.
	edge := make([]byte, 3*winSize)
	copy(edge[len(edge)/2-winSize:], "zzzzIJKLMyyyyNOP")
	copy(edge[len(edge)/2:], "zzzzABCDyyyyEFGH")
	few := make([]byte, 2*winSize)
	for i := range few {
		few[i] = "ab"[rng.Intn(2)]
	}
	runs := make([]byte, 0, 2*winSize)
	for len(runs) < 2*winSize-64 {
		runs = append(runs, bytes.Repeat([]byte{byte(rng.Intn(3))}, 1+rng.Intn(40))...)
	}
	// Matches longer than the window, with a little to search after the last.
	long := bytes.Repeat(far[:300], 3*winSize/300)
	long = append(append(append(long, few[:winSize/4]...), long...), few[:100]...)
	inputs["far"], inputs["edge"], inputs["few"], inputs["runs"], inputs["long"] = far, edge, few, runs, long
	for name, in := range inputs {
		src := guardedTail(t, len(in))
		copy(src, in)
		for _, depth := range []int{1, 2, 512, winSize} {
			t.Run(fmt.Sprintf("%s/depth=%d", name, depth), func(t *testing.T) {
				for _, room := range []int{1, 2, hcSeqs} {
					if len(src) <= winSize {
						checkHCNext[uint16](t, src, 0, depth, room)
					}
					checkHCNext[int32](t, src, 0, depth, room)
					checkHCNext[int32](t, src, len(src)/2, depth, room)
				}
			})
		}
	}
}

// FuzzHCNextDifferential fuzzes the HC match finder against nextGo. If gap is
// not 0, data is followed by filler and itself again, so that its copy is
// about a window away, for the 32-bit tables.
func FuzzHCNextDifferential(f *testing.F) {
	for _, data := range compressionInputs() {
		if len(data) <= 4096 {
			f.Add(data, uint8(255), uint8(0))
			f.Add(data, uint8(1), uint8(128))
		}
	}
	for _, data := range corpusFiles(f, "../../fuzz/corpus", 4<<10) {
		f.Add(data, uint8(255), uint8(128))
	}
	const maxData = 8 << 10
	guarded := guardedTail(f, winSize+2*maxData)
	f.Fuzz(func(t *testing.T, data []byte, depth, gap uint8) {
		data = data[:min(len(data), maxData)]
		d := int(depth) + 1
		if gap == 0 {
			src := guarded[len(guarded)-len(data):]
			copy(src, data)
			for _, room := range []int{1, 3} {
				checkHCNext[uint16](t, src, 0, d, room)
				checkHCNext[int32](t, src, 0, d, room)
			}
			return
		}
		// The copy starts winSize-128 to winSize+127 bytes after data.
		second := winSize + int(gap) - 128
		src := guarded[len(guarded)-second-len(data):]
		copy(src, data)
		for i := len(data); i < second; i++ {
			src[i] = byte(i * i >> 8) // few matches
		}
		copy(src[second:], data)
		checkHCNext[int32](t, src, second, d, 1)
		checkHCNext[int32](t, src, second, d, 3)
	})
}
