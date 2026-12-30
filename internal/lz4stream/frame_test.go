package lz4stream

import (
	"bytes"
	"fmt"
	"strings"
	"testing"

	"github.com/pierrec/lz4/v4/internal/lz4block"
)

func TestFrameDescriptor(t *testing.T) {
	for _, tc := range []struct {
		flags             string
		bsum, csize, csum bool
		size              uint64
		bsize             uint32
	}{
		{"\x64\x40\xa7", false, false, true, 0, lz4block.Block64Kb},
		{"\x64\x50\x08", false, false, true, 0, lz4block.Block256Kb},
		{"\x64\x60\x85", false, false, true, 0, lz4block.Block1Mb},
		{"\x64\x70\xb9", false, false, true, 0, lz4block.Block4Mb},
	} {
		s := tc.flags
		label := fmt.Sprintf("%02x %02x %02x", s[0], s[1], s[2])
		t.Run(label, func(t *testing.T) {
			r := strings.NewReader(tc.flags)
			f := NewFrame()
			f.next = atDescriptor
			if err := f.ParseHeaders(r); err != nil {
				t.Fatal(err)
			}
			fd := f.Descriptor

			if got, want := fd.flags.BlockChecksum(), tc.bsum; got != want {
				t.Fatalf("got %v; want %v\n", got, want)
			}
			if got, want := fd.flags.Size(), tc.csize; got != want {
				t.Fatalf("got %v; want %v\n", got, want)
			}
			if got, want := fd.flags.ContentChecksum(), tc.csum; got != want {
				t.Fatalf("got %v; want %v\n", got, want)
			}
			if got, want := fd.contentSize, tc.size; got != want {
				t.Fatalf("got %v; want %v\n", got, want)
			}
			if got, want := fd.flags.BlockSizeIndex(), lz4block.Index(tc.bsize); got != want {
				t.Fatalf("got %v; want %v\n", got, want)
			}

			buf := new(bytes.Buffer)
			fd.initW()
			fd.checksum = 0
			if err := fd.Write(f, buf); err != nil {
				t.Fatal(err)
			}
			// Skip the magic number set in the first 4 bytes.
			if got, want := buf.String()[4:], tc.flags; got != want {
				t.Fatalf("got %q; want %q\n", got, want)
			}
		})
	}
}

func TestFrameDataBlock(t *testing.T) {
	const sample = "abcd4566878dsvddddddqvq&&&&&((èdvshdvsvdsdh)"
	min := func(a, b int) int {
		if a < b {
			return a
		}
		return b
	}
	for _, tc := range []struct {
		data string
		size uint32
	}{
		{"", lz4block.Block64Kb},
		{sample, lz4block.Block64Kb},
		{strings.Repeat(sample, 10), lz4block.Block64Kb},
		{strings.Repeat(sample, 5000), lz4block.Block256Kb},
		{strings.Repeat(sample, 5000), lz4block.Block1Mb},
		{strings.Repeat(sample, 23000), lz4block.Block1Mb},
		{strings.Repeat(sample, 93000), lz4block.Block4Mb},
		{strings.Repeat("a", 100), lz4block.Block4Mb},
		{strings.Repeat("a", 1<<20), lz4block.Block4Mb},
		{strings.Repeat("a", 4<<20), lz4block.Block4Mb},
		// 8 MiB means a legacy frame.
		{sample, lz4block.Block8Mb},
		{strings.Repeat("a", 5<<20), lz4block.Block8Mb},
		{strings.Repeat("a", 8<<20), lz4block.Block8Mb},
	} {
		label := fmt.Sprintf("%s (%d)", tc.data[:min(len(tc.data), 10)], len(tc.data))
		t.Run(label, func(t *testing.T) {
			data := tc.data
			size := tc.size
			zbuf := new(bytes.Buffer)
			f := NewFrame()
			f.Descriptor.flags.BlockSizeIndexSet(lz4block.Index(size))
			if size == lz4block.Block8Mb {
				f.legacy = true
				f.Descriptor.flags = 0
			}

			block := NewFrameDataBlock(f)
			block.Compress(f, []byte(data), lz4block.Fast)
			if err := block.Write(f, zbuf); err != nil {
				t.Fatal(err)
			}

			f.next = atBlock
			f.size = 1 // not that of a kernel image
			f.most = lz4block.CompressBlockBound(int(size))
			if err := block.Read(f, zbuf); err != nil {
				t.Fatal(err)
			}
			buf := make([]byte, block.MaxLen(f))
			buf, err := block.Uncompress(f, buf, nil, false)
			if err != nil {
				t.Fatal(err)
			}
			if got, want := len(buf), len(data); got != want {
				t.Fatalf("got %d; want %d", got, want)
			}
			if got, want := string(buf), data; got != want {
				t.Fatalf("got %q; want %q", got, want)
			}
		})
	}
}

// Ensure the single data block used in non concurrent mode is reused
// across resets rather than allocated on every init.
func TestBlocksReuseBlockAcrossReset(t *testing.T) {
	for _, name := range []string{"reader", "writer"} {
		f := NewFrame()
		f.Descriptor.flags.BlockSizeIndexSet(lz4block.Index(lz4block.Block64Kb))
		init := func() {
			if name == "reader" {
				if _, err := f.InitR(strings.NewReader(""), 1, nil); err != nil {
					t.Fatal(err)
				}
			} else {
				f.InitW(&bytes.Buffer{}, 1, false)
			}
			f.Blocks.Block.Compress(f, []byte("a block"), lz4block.Fast)
		}
		init()
		block := f.Blocks.Block
		if block == nil || block.data == nil {
			t.Fatalf("%s: no block after init", name)
		}
		f.Reset(1)
		if block.data != nil {
			t.Fatalf("%s: block buffer not released by Reset", name)
		}
		init()
		if f.Blocks.Block != block {
			t.Errorf("%s: block not reused after Reset", name)
		}
		if f.Blocks.Block.data == nil {
			t.Errorf("%s: reused block has no buffer", name)
		}
	}
}
