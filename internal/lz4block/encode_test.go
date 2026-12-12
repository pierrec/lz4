package lz4block

import (
	"bytes"
	"math/rand"
	"testing"
)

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
			if len(tc.src) > 0 && len(tc.src) <= 131072 {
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

	var cAsm, cGo Compressor
	f.Fuzz(func(t *testing.T, src []byte, dstLen uint32) {
		bound := CompressBlockBound(len(src))
		if int(dstLen) > bound {
			dstLen = uint32(bound)
		}

		// 1. Differential check at fuzzed dstLen (including tight/short dst).
		dstAsm := make([]byte, dstLen)
		dstGo := make([]byte, dstLen)
		cAsm.reset()
		cGo.reset()
		diAsm, anchorAsm := compressBlockCore(dstAsm, src, &cAsm.table, &cAsm.inUse)
		diGo, anchorGo := compressBlockCoreGo(dstGo, src, &cGo.table, &cGo.inUse)
		if diAsm != diGo || anchorAsm != anchorGo {
			t.Fatalf("len(src)=%d dstLen=%d: asm=(%d,%d) != go=(%d,%d)", len(src), dstLen, diAsm, anchorAsm, diGo, anchorGo)
		}
		if diAsm > 0 && !bytes.Equal(dstAsm[:diAsm], dstGo[:diGo]) {
			t.Fatalf("len(src)=%d dstLen=%d: output bytes differ", len(src), dstLen)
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
