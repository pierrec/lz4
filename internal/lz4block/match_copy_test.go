package lz4block

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand"
	"testing"
)

// These tests directly exercise the match-copy paths in decodeBlock with
// hand-assembled LZ4 blocks, so they fail loudly if a specific (offset,
// matchlen) combination regresses. They were written after an arm64
// implementation hit a silent CCMP immediate truncation that only corrupted
// output on specific offsets — TestCompressUncompressBlock caught it late
// (one failing byte far into a large input), while TestMatchCopyMatrix
// reproduces the failure on the very first out-of-range combination.

// buildSingleMatchBlock produces an LZ4 block consisting of:
//   - `prefix` bytes of deterministic literal content, and
//   - a single match of length `mlen` at back-reference distance `offset`.
//
// Returns the compressed block and the expected decompressed output.
func buildSingleMatchBlock(prefix, offset, mlen int) (compressed, decoded []byte) {
	if prefix < offset {
		panic("prefix must be >= offset so the match has valid source data")
	}
	if mlen < minMatch {
		panic("match length must be >= minMatch")
	}

	decoded = make([]byte, prefix+mlen)
	for i := range prefix {
		decoded[i] = byte(i%253 + 1) // non-zero so errors are obvious
	}
	for i := range mlen {
		decoded[prefix+i] = decoded[prefix+i-offset]
	}

	var buf bytes.Buffer
	writeToken(&buf, prefix, mlen-minMatch)
	buf.Write(decoded[:prefix])
	off := make([]byte, 2)
	binary.LittleEndian.PutUint16(off, uint16(offset))
	buf.Write(off)
	if rawM := mlen - minMatch; rawM >= 15 {
		writeExtended(&buf, rawM-15)
	}
	return buf.Bytes(), decoded
}

func writeToken(buf *bytes.Buffer, litlen, rawMatch int) {
	tokLit := min(litlen, 15)
	tokM := min(rawMatch, 15)
	buf.WriteByte(byte((tokLit << 4) | tokM))
	if litlen >= 15 {
		writeExtended(buf, litlen-15)
	}
}

func writeExtended(buf *bytes.Buffer, rem int) {
	for rem >= 255 {
		buf.WriteByte(0xFF)
		rem -= 255
	}
	buf.WriteByte(byte(rem))
}

// TestMatchCopySingle covers representative single-match cases spanning each
// of the fast paths (4-byte, 8-byte, and 16-byte) and each of the tricky
// cycling boundaries (offset == matchlen, offset == 8, etc.).
func TestMatchCopySingle(t *testing.T) {
	cases := []struct {
		name         string
		offset, mlen int
		prefix       int // defaults to offset when 0
	}{
		{"off1_len8_rle", 1, 8, 64},       // splat, byte RLE
		{"off1_len100_rle", 1, 100, 64},   // splat, long RLE
		{"off2_len16_rle", 2, 16, 64},     // splat halfword
		{"off3_len16_rle", 3, 16, 64},     // tile path, exactly one prefill
		{"off4_len8", 4, 8, 64},           // word-splat path
		{"off8_len8", 8, 8, 64},           // shortcut 8+8+2 boundary
		{"off8_len18", 8, 18, 64},         // shortcut + match-len boundary
		{"off8_len31", 8, 31, 64},         // copyMatchLoop8 at offset=8 (below tile threshold)
		{"off8_len32", 8, 32, 64},         // offset-8 tile: exactly the threshold
		{"off8_len100", 8, 100, 64},       // offset-8 tile with 8B + byte tail
		{"off16_len32", 16, 32, 64},       // offset-16 tile, no tail
		{"off16_len47", 16, 47, 64},       // offset-16 tile with 15-byte tail
		{"off12_len64", 12, 64, 64},       // 9..15 generic tile (prefill 12)
		{"off17_len32", 17, 32, 64},       // 32B tile: prefill 17 = 2x8 + 1, no tile iteration
		{"off24_len96", 24, 96, 64},       // 32B tile: prefill 3x8, three iterations
		{"off31_len4096", 31, 4096, 64},   // 32B tile: long
		{"off16_len16", 16, 16, 64},       // offset >= 16 but < 32
		{"off16_len100", 16, 100, 64},     // offset < 32: must use 8B loop
		{"off32_len16", 32, 16, 64},       // smallest 16B-eligible
		{"off32_len32", 32, 32, 64},       // two 16B iters
		{"off32_len100", 32, 100, 128},    // longer
		{"off64_len4096", 64, 4096, 8192}, // bulk
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			prefix := c.prefix
			if prefix == 0 {
				prefix = c.offset
			}
			src, want := buildSingleMatchBlock(prefix, c.offset, c.mlen)
			dst := make([]byte, len(want))
			n := decodeBlock(dst, src, nil)
			if n != len(want) {
				t.Fatalf("decode returned %d, want %d", n, len(want))
			}
			if !bytes.Equal(dst[:n], want) {
				for i := range n {
					if dst[i] != want[i] {
						t.Fatalf("first mismatch at byte %d: got 0x%02x want 0x%02x",
							i, dst[i], want[i])
					}
				}
			}
		})
	}
}

// TestMatchCopyMatrix exhaustively sweeps (offset, matchlen) over the ranges
// most likely to expose addressing-mode or threshold bugs. Each combination
// is decoded and diffed against the naive reference built in memory.
func TestMatchCopyMatrix(t *testing.T) { testMatchCopyMatrix(t) }

func testMatchCopyMatrix(t *testing.T) {
	// Offsets: cover 1..7 (splat/tile paths), every offset in 8..31 (the
	// 8-byte loop and the offset-8/16/9..15/17..31 tile paths, whose
	// prefill and tail handling depend on offset%8 and on the exact
	// remaining length), and 32+ (16B loop / memmove). Include the exact
	// threshold points plus a scattering above.
	offsets := []int{1, 2, 3, 4, 5, 6, 7}
	for o := 8; o <= 33; o++ {
		offsets = append(offsets, o)
	}
	offsets = append(offsets, 48, 63, 64, 65, 96, 127, 128, 200, 255, 1024, 4096, 20000)
	// Match lengths: every integer from 4..64 catches off-by-one issues in
	// all the loops; then a few large values exercise the bulk-copy path,
	// the unrolled 64-byte loops, and the grow-then-stream copy of long
	// matches with offset >= 32 (from 256 bytes, streaming from P >= 512;
	// up to 64KiB on arm64).
	var mlens []int
	for l := minMatch; l <= 64; l++ {
		mlens = append(mlens, l)
	}
	mlens = append(mlens, 65, 66, 71, 72, 79, 80, 95, 96, 100, 127, 128, 255, 256, 1023, 1024, 1025, 1100, 4096, 16383, 16385, 40000, 64<<10, 64<<10+1)

	for _, off := range offsets {
		for _, mlen := range mlens {
			prefix := max(off, 16)
			src, want := buildSingleMatchBlock(prefix, off, mlen)
			dst := make([]byte, len(want))
			n := decodeBlock(dst, src, nil)
			if n != len(want) {
				t.Fatalf("off=%d mlen=%d: decode returned %d, want %d",
					off, mlen, n, len(want))
			}
			if !bytes.Equal(dst[:n], want) {
				for i := range n {
					if dst[i] != want[i] {
						t.Fatalf("off=%d mlen=%d: first mismatch at byte %d: got 0x%02x want 0x%02x",
							off, mlen, i, dst[i], want[i])
					}
				}
			}
		}
	}
}

// TestLiteralCopyLengths sweeps every literal length through the inline
// literal copies (fixed-size, 16 and 32 bytes per iteration, and their tails)
// up to past the memmove threshold. The literals are followed by a match, or
// end the block with room left in dst. Both buffers end at an inaccessible
// page, so copying past the end of either faults.
func TestLiteralCopyLengths(t *testing.T) {
	srcBuf, dstBuf := guardedTail(t, 1<<10), guardedTail(t, 1<<10)
	for lit := 1; lit <= 300; lit++ {
		for _, c := range []struct{ mlen, slack int }{
			{minMatch, 0}, {40, 0}, {0, 0}, {0, 16}, {0, 31}, {0, 32}, {0, 33}, {0, 64},
		} {
			var block, want []byte
			if c.mlen > 0 {
				block, want = buildSingleMatchBlock(lit, 1, c.mlen)
			} else {
				want = make([]byte, lit)
				for i := range want {
					want[i] = byte(i + 1)
				}
				block = appendSeq(nil, want, 0, 0)
			}
			src := srcBuf[len(srcBuf)-len(block):]
			copy(src, block)
			dst := dstBuf[len(dstBuf)-len(want)-c.slack:]
			clear(dst)
			n := decodeBlock(dst, src, nil)
			if n != len(want) || !bytes.Equal(dst[:n], want) {
				t.Fatalf("lit=%d mlen=%d slack=%d: decode returned %d, want %d",
					lit, c.mlen, c.slack, n, len(want))
			}
		}
	}
}

// TestMatchCopyChained runs many matches back-to-back so a bug that leaks
// register state between match-copy invocations shows up as corruption in a
// later match — which is exactly the kind of bug
// TestCompressUncompressBlock only finds incidentally.
func TestMatchCopyChained(t *testing.T) {
	const prefix = 256
	var buf bytes.Buffer

	want := make([]byte, prefix)
	for i := range want {
		want[i] = byte(i%253 + 1)
	}

	// Seq 0: entire prefix as literals + a first large match.
	{
		off := 64
		mlen := 200
		writeToken(&buf, prefix, mlen-minMatch)
		buf.Write(want[:prefix])
		off2 := make([]byte, 2)
		binary.LittleEndian.PutUint16(off2, uint16(off))
		buf.Write(off2)
		if rawM := mlen - minMatch; rawM >= 15 {
			writeExtended(&buf, rawM-15)
		}
		start := len(want)
		for i := range mlen {
			want = append(want, want[start-off+i])
		}
	}

	// Many follow-on matches with no literals between them, varying offset
	// and match length across thresholds.
	for i := range 40 {
		off := 8 + (i*3)%120 // sweep small + medium + large offsets
		mlen := 16 + (i*7)%200
		writeToken(&buf, 0, mlen-minMatch)
		off2 := make([]byte, 2)
		binary.LittleEndian.PutUint16(off2, uint16(off))
		buf.Write(off2)
		if rawM := mlen - minMatch; rawM >= 15 {
			writeExtended(&buf, rawM-15)
		}
		start := len(want)
		for j := range mlen {
			want = append(want, want[start-off+j])
		}
	}

	// Trailing literal-only sequence so the block ends correctly.
	tail := []byte{0xAA, 0xBB, 0xCC, 0xDD}
	writeToken(&buf, len(tail), 0)
	buf.Write(tail)
	want = append(want, tail...)

	dst := make([]byte, len(want))
	n := decodeBlock(dst, buf.Bytes(), nil)
	if n != len(want) {
		t.Fatalf("decode returned %d, want %d", n, len(want))
	}
	if !bytes.Equal(dst[:n], want) {
		for i := range n {
			if dst[i] != want[i] {
				t.Fatalf("first mismatch at byte %d: got 0x%02x want 0x%02x", i, dst[i], want[i])
			}
		}
	}
}

// TestMatchCopyMatrixSlack repeats the matrix sweep into a dst that has
// room past the decoded output. TestMatchCopyMatrix sizes dst exactly, so
// every match tail runs against the end of the buffer; this variant takes
// the paths that may store past the end of the match (the overrun is
// inside dst and is not part of the returned output).
func TestMatchCopyMatrixSlack(t *testing.T) {
	offsets := []int{1, 2, 3, 4, 5, 6, 7}
	for o := 8; o <= 33; o++ {
		offsets = append(offsets, o)
	}
	offsets = append(offsets, 48, 63, 64, 65, 96, 127, 128, 200, 255, 256, 1024, 4096, 20000)
	var mlens []int
	for l := minMatch; l <= 64; l++ {
		mlens = append(mlens, l)
	}
	mlens = append(mlens, 65, 66, 71, 72, 79, 80, 95, 96, 100, 127, 128, 255, 256, 257, 1023, 1024, 1025, 1100, 4096, 16383, 16385, 40000)

	for _, off := range offsets {
		for _, mlen := range mlens {
			prefix := max(off, 16)
			src, want := buildSingleMatchBlock(prefix, off, mlen)
			for _, slack := range []int{1, 15, 16, 31, 32, 64} {
				dst := make([]byte, len(want)+slack)
				n := decodeBlock(dst, src, nil)
				if n != len(want) {
					t.Fatalf("off=%d mlen=%d slack=%d: decode returned %d, want %d",
						off, mlen, slack, n, len(want))
				}
				if !bytes.Equal(dst[:n], want) {
					for i := range n {
						if dst[i] != want[i] {
							t.Fatalf("off=%d mlen=%d slack=%d: first mismatch at byte %d: got 0x%02x want 0x%02x",
								off, mlen, slack, i, dst[i], want[i])
						}
					}
				}
			}
		}
	}
}

// TestMatchCopyRandomSequences decodes seeded random blocks of many
// sequences with small, medium and large offsets and lengths, so the
// paths interact in orders the single-match tests do not produce. The
// output buffer carries guard bytes after dst to catch any store past the
// slice the decoder was given.
func TestMatchCopyRandomSequences(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	const guard = 64
	for iter := range 4000 {
		var buf bytes.Buffer
		var want []byte
		nseq := 1 + rng.Intn(24)
		for i := range nseq {
			litlen := rng.Intn(20)
			if rng.Intn(8) == 0 {
				litlen = rng.Intn(300)
			}
			if len(want) == 0 && litlen == 0 {
				litlen = 1
			}
			lit := make([]byte, litlen)
			rng.Read(lit)
			last := i == nseq-1
			if last {
				writeToken(&buf, litlen, 0)
				buf.Write(lit)
				want = append(want, lit...)
				break
			}
			mlen := minMatch + rng.Intn(40)
			switch rng.Intn(6) {
			case 0:
				mlen = minMatch + rng.Intn(600)
			case 1:
				mlen = minMatch + 200 + rng.Intn(2000)
			}
			writeToken(&buf, litlen, mlen-minMatch)
			buf.Write(lit)
			want = append(want, lit...)
			var off int
			switch rng.Intn(4) {
			case 0:
				off = 1 + rng.Intn(8)
			case 1:
				off = 1 + rng.Intn(40)
			default:
				off = 1 + rng.Intn(600)
			}
			if off > len(want) {
				off = len(want)
			}
			o := make([]byte, 2)
			binary.LittleEndian.PutUint16(o, uint16(off))
			buf.Write(o)
			if rawM := mlen - minMatch; rawM >= 15 {
				writeExtended(&buf, rawM-15)
			}
			start := len(want)
			for j := 0; j < mlen; j++ {
				want = append(want, want[start-off+j])
			}
		}
		src := buf.Bytes()
		for _, slack := range []int{0, 7, 33} {
			dst := make([]byte, len(want)+slack+guard)
			n := decodeBlock(dst[:len(want)+slack], src, nil)
			if n != len(want) {
				t.Fatalf("iter %d slack %d: decode returned %d, want %d", iter, slack, n, len(want))
			}
			if !bytes.Equal(dst[:n], want) {
				for i := range n {
					if dst[i] != want[i] {
						t.Fatalf("iter %d slack %d: first mismatch at byte %d of %d", iter, slack, i, n)
					}
				}
			}
			for i := len(want) + slack; i < len(dst); i++ {
				if dst[i] != 0 {
					t.Fatalf("iter %d slack %d: guard byte %d written", iter, slack, i-len(want)-slack)
				}
			}
		}
	}
}

// TestMatchCopyDict decodes single matches that start in the dictionary and
// either end there or continue into dst, for many distances and lengths.
// The dictionary and src end at an inaccessible page, so over-reads fault. The
// main loop takes only matches with room after them, hence the slack.
func TestMatchCopyDict(t *testing.T) {
	const dictLen = 2000
	dict := guardedTail(t, dictLen)
	rand.New(rand.NewSource(1)).Read(dict)
	srcBuf := guardedTail(t, 1<<12)

	var mlens []int
	for l := minMatch; l <= 40; l++ {
		mlens = append(mlens, l)
	}
	mlens = append(mlens, 47, 48, 63, 64, 100, 255, 256, 1023, 1024, 1025, 1999, 2000, 3000, 20000)

	for _, lit := range []int{0, 5} {
		lits := []byte("abcde")[:lit]
		for _, d := range []int{1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 100, 1999, 2000} {
			for _, mlen := range mlens {
				off := lit + d
				var buf bytes.Buffer
				writeToken(&buf, lit, mlen-minMatch)
				buf.Write(lits)
				buf.Write([]byte{byte(off), byte(off >> 8)})
				if rawM := mlen - minMatch; rawM >= 15 {
					writeExtended(&buf, rawM-15)
				}
				writeToken(&buf, 1, 0)
				buf.WriteByte('x')

				want := append([]byte(nil), lits...)
				for range mlen {
					if p := len(want) - off; p < 0 {
						want = append(want, dict[dictLen+p])
					} else {
						want = append(want, want[p])
					}
				}
				want = append(want, 'x')

				src := srcBuf[len(srcBuf)-buf.Len():]
				copy(src, buf.Bytes())
				for i, decode := range []func(dst, src, dict []byte) int{decodeBlock, decodeAfterDict} {
					for _, slack := range []int{0, 400} {
						dst := make([]byte, len(want)+slack)
						if n := decode(dst, src, dict); n != len(want) {
							t.Fatalf("%d: lit=%d d=%d mlen=%d slack=%d: decode returned %d, want %d", i, lit, d, mlen, slack, n, len(want))
						}
						for j := range want {
							if dst[j] != want[j] {
								t.Fatalf("%d: lit=%d d=%d mlen=%d slack=%d: first mismatch at byte %d of %d", i, lit, d, mlen, slack, j, len(want))
							}
						}
						if d == dictLen {
							// The same match from before a shorter dict.
							for _, k := range []int{1, 100} {
								if n := decode(dst, src, dict[k:]); n >= 0 {
									t.Fatalf("%d: lit=%d mlen=%d slack=%d: decode returned %d for a match from %d bytes before dict", i, lit, mlen, slack, n, k)
								}
							}
						}
					}
				}
			}
		}
	}
}

// TestMatchCopyDictLowAddress enters the shortcut with a destination below
// the match offset. Unsigned pointer subtraction must fall back to dictionary
// handling instead of rejecting the block.
func TestMatchCopyDictLowAddress(t *testing.T) {
	dst := lowBuffer(t, 33)
	dict := guardedTail(t, winMask)
	copy(dict, "dict")
	block := appendSeq(nil, nil, winMask, minMatch)
	block = appendSeq(block, []byte("abcdefghijklmn"), 0, 0)
	src := guardedTail(t, len(block))
	copy(src, block)
	want := []byte("dictabcdefghijklmn")
	n := decodeBlock(dst, src, dict)
	if n != len(want) {
		t.Fatalf("decodeBlock = %d, want %d", n, len(want))
	}
	if !bytes.Equal(dst[:n], want) {
		t.Fatalf("decodeBlock = %q, want %q", dst[:n], want)
	}
}

// BenchmarkDecodeLongCopy measures single sequences whose literal run or
// match is far longer than any inline copy loop: incompressible data (one
// long literal), runs of a repeated short pattern such as zeros (one long
// overlapping match), and long non-overlapping matches. Compare against
// -tags noasm, which copies these with runtime.memmove.
func BenchmarkDecodeLongCopy(b *testing.B) {
	type bench struct {
		name         string
		src, decoded []byte
	}
	var benches []bench
	for _, size := range []struct {
		name string
		n    int
	}{{"1K", 1 << 10}, {"4K", 4 << 10}, {"16K", 16 << 10}, {"32K", 32 << 10}, {"48K", 48 << 10}, {"64K", 64 << 10}, {"256K", 256 << 10}, {"1M", 1 << 20}, {"4M", 4 << 20}} {
		n := size.n
		src, dec := buildSingleMatchBlock(n, 1, minMatch)
		benches = append(benches, bench{"literal/" + size.name, src, dec})

		for _, offset := range []int{1, 2, 3, 4, 7, 8, 16, 24, 31, 64, 1024} {
			prefix := max(offset, 16)
			src, dec := buildSingleMatchBlock(prefix, offset, n)
			benches = append(benches, bench{fmt.Sprintf("overlap%d/%s", offset, size.name), src, dec})
		}
	}
	// Non-overlapping: 32K of literals, then a 32K match of them.
	src, dec := buildSingleMatchBlock(32<<10, 32<<10, 32<<10)
	benches = append(benches, bench{"nonoverlap/64K", src, dec})

	// Matches that lie entirely in a 32K dictionary: 200 matches of 64 bytes,
	// and one 30K match.
	dict := make([]byte, 32<<10)
	rand.New(rand.NewSource(1)).Read(dict)
	dictBlock := func(n, mlen int) bench {
		var buf bytes.Buffer
		var want []byte
		for i := range n {
			offset := len(want) + len(dict) - (i*7919)%(len(dict)-mlen)
			start := len(dict) + len(want) - offset
			writeToken(&buf, 0, mlen-minMatch)
			buf.Write([]byte{byte(offset), byte(offset >> 8)})
			if rawM := mlen - minMatch; rawM >= 15 {
				writeExtended(&buf, rawM-15)
			}
			want = append(want, dict[start:start+mlen]...)
		}
		writeToken(&buf, 1, 0)
		buf.WriteByte('x')
		want = append(want, 'x')
		return bench{fmt.Sprintf("dict%dx%d", n, mlen), buf.Bytes(), want}
	}
	dictBenches := []bench{dictBlock(200, 64), dictBlock(1, 30000)}

	run := func(bc bench, dict []byte) {
		b.Run(bc.name, func(b *testing.B) {
			dst := make([]byte, len(bc.decoded))
			if n := decodeBlock(dst, bc.src, dict); n != len(bc.decoded) || !bytes.Equal(dst, bc.decoded) {
				b.Fatalf("decodeBlock = %d, want %d and matching output", n, len(bc.decoded))
			}
			b.SetBytes(int64(len(bc.decoded)))
			b.ResetTimer()
			for i := 0; i < b.N; i++ {
				decodeBlock(dst, bc.src, dict)
			}
		})
	}
	for _, bc := range benches {
		run(bc, nil)
	}
	for _, bc := range dictBenches {
		run(bc, dict)
	}
}

// TestShortcutBounds puts both buffers against an inaccessible page. Short
// sequences exercise the shortcut and then leave it at each tail boundary.
func TestShortcutBounds(t *testing.T) {
	srcBuf, dstBuf := guardedTail(t, 128), guardedTail(t, 128)
	prefix := appendSeq(nil, testPattern(8, 1), 8, 8)
	for lit := 0; lit <= 49; lit++ {
		for _, match := range []int{4, 18, 19} {
			for _, offset := range []int{0, 1, 8, 32} {
				for tail := 0; tail <= 18; tail++ {
					block := appendSeq(append([]byte(nil), prefix...), testPattern(lit, 2), offset, match)
					block = appendSeq(block, testPattern(tail, 3), 0, 0)
					// Include truncated offsets, extensions and final literals.
					for _, end := range []int{len(prefix) + 1, len(prefix) + 1 + lit, len(prefix) + 2 + lit, len(prefix) + 3 + lit, len(block)} {
						src := srcBuf[len(srcBuf)-end:]
						copy(src, block[:end])
						for _, size := range []int{31, 32, 33, 16 + lit + match + tail} {
							dst := dstBuf[len(dstBuf)-size:]
							clear(dst)
							dict := []byte("0123456789abcdef0123456789abcdef")
							want := make([]byte, size)
							wn := decodeBlockGo(want, src, dict)
							n := decodeBlock(dst, src, dict)
							if (n < 0) != (wn < 0) || n >= 0 && (n != wn || !bytes.Equal(dst[:n], want[:wn])) {
								t.Fatalf("lit=%d match=%d offset=%d tail=%d end=%d dst=%d: got %d, want %d", lit, match, offset, tail, end, size, n, wn)
							}
						}
					}
				}
			}
		}
	}
}
