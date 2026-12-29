package lz4_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"os"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"testing/iotest"
	"time"

	"github.com/pierrec/lz4/v4"
)

func _o(s ...lz4.Option) []lz4.Option {
	return s
}

func TestReader(t *testing.T) {
	goldenFiles := []struct {
		name   string
		isText bool
	}{
		{
			name:   "testdata/e.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/gettysburg.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/Mark.Twain-Tom.Sawyer.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/Mark.Twain-Tom.Sawyer_long.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/Mark.Twain-Tom.Sawyer_linked.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/pg1661.txt.lz4",
			isText: false,
		},
		{
			name:   "testdata/pi.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/random.data.lz4",
			isText: false,
		},
		{
			name:   "testdata/repeat.txt.lz4",
			isText: true,
		},
		{
			name:   "testdata/pg_control.tar.lz4",
			isText: false,
		},
	}

	for _, golden := range goldenFiles {
		for _, opts := range [][]lz4.Option{
			nil,
			_o(lz4.ConcurrencyOption(-1)),
		} {
			fname := golden.name
			isText := golden.isText
			label := fmt.Sprintf("%s %v", fname, opts)
			t.Run(label, func(t *testing.T) {
				t.Parallel()

				f, err := os.Open(fname)
				if err != nil {
					t.Fatal(err)
				}
				defer f.Close()

				_raw := loadGolden(t, fname)
				var raw []byte
				if isText && runtime.GOOS == "windows" {
					raw = []byte(strings.ReplaceAll(string(_raw), "\r\n", "\n"))
				} else {
					raw = _raw
				}

				out := new(bytes.Buffer)
				zr := lz4.NewReader(f)
				if err := zr.Apply(opts...); err != nil {
					t.Fatal(err)
				}
				n, err := io.Copy(out, zr)
				if err != nil {
					t.Error(err)
				}

				if got, want := int(n), len(raw); got != want {
					t.Errorf("invalid size: got %d; want %d", got, want)
				}

				if got, want := out.Bytes(), raw; !reflect.DeepEqual(got, want) {
					t.Fatal("uncompressed data does not match original")
				}

				if len(raw) < 20 {
					return
				}

				f2, err := os.Open(fname)
				if err != nil {
					t.Fatal(err)
				}
				defer f2.Close()

				out.Reset()
				zr = lz4.NewReader(f2)
				_, err = io.CopyN(out, zr, 10)
				if err != nil {
					t.Fatal(err)
				}
				if !reflect.DeepEqual(out.Bytes(), raw[:10]) {
					t.Fatal("partial read does not match original")
				}
			})
		}
	}
}

func TestReader_Reset(t *testing.T) {
	data := pg1661LZ4
	buf := new(bytes.Buffer)
	src := bytes.NewReader(data)
	zr := lz4.NewReader(src)

	// Partial read.
	_, _ = io.CopyN(buf, zr, int64(len(data))/2)

	buf.Reset()
	src.Reset(data)
	// Another time to maybe trigger some edge case.
	src.Reset(data)
	zr.Reset(src)
	if _, err := io.Copy(buf, zr); err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(buf.Bytes(), pg1661) {
		t.Fatal("result does not match original")
	}
}

func TestReader_Append(t *testing.T) {
	data := randomAppendedLZ4

	src := bytes.NewReader(data)
	zr := lz4.NewReader(src)

	b, err := io.ReadAll(zr)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(b, random) {
		t.Fatal("result does not match original")
	}
}

type brokenWriter int

func (w *brokenWriter) Write(p []byte) (n int, err error) {
	n = len(p)
	if n > int(*w) {
		n = int(*w)
		err = errors.New("broken")
	}
	*w -= brokenWriter(n)
	return
}

// WriteTo should report the number of bytes successfully written,
// not the number successfully decompressed.
func TestWriteToBrokenWriter(t *testing.T) {
	const capacity = 10
	w := brokenWriter(capacity)
	r := lz4.NewReader(bytes.NewReader(pg1661LZ4))

	n, err := r.WriteTo(&w)
	switch {
	case n > capacity:
		t.Errorf("reported number of bytes written %d too big", n)
	case err == nil:
		t.Error("no error from broken Writer")
	case err.Error() != "broken":
		t.Errorf("unexpected error %q", err.Error())
	}
}

func TestReaderLegacy(t *testing.T) {
	goldenFiles := []string{
		"testdata/vmlinux_LZ4_19377.lz4",
		"testdata/Mark.Twain-Tom.Sawyer_legacy.txt.lz4",
	}

	for _, fname := range goldenFiles {
		for _, opts := range [][]lz4.Option{
			nil,
			_o(lz4.ConcurrencyOption(-1)),
		} {
			label := fmt.Sprintf("%s %v", fname, opts)
			t.Run(label, func(t *testing.T) {
				fname := fname
				t.Parallel()

				var out bytes.Buffer
				rawfile := strings.Replace(fname, ".lz4", ".gz", 1)
				raw := loadGolden(t, rawfile)

				f, err := os.Open(fname)
				if err != nil {
					t.Fatal(err)
				}
				defer f.Close()

				zr := lz4.NewReader(f)
				if err := zr.Apply(opts...); err != nil {
					t.Fatal(err)
				}
				n, err := io.Copy(&out, zr)
				if err != nil {
					t.Log(err, n) // Both sample files are followed by undecodable data.
				}

				if got, want := int(n), len(raw); got != want {
					t.Errorf("invalid sizes: got %d; want %d", got, want)
				}

				if got, want := out.Bytes(), raw; !bytes.Equal(got, want) {
					t.Fatal("uncompressed data does not match original")
				}

				if len(raw) < 20 {
					return
				}

				f2, err := os.Open(fname)
				if err != nil {
					t.Fatal(err)
				}
				defer f2.Close()

				out.Reset()
				zr = lz4.NewReader(f2)
				_, err = io.CopyN(&out, zr, 10)
				if err != nil {
					t.Fatal(err)
				}

				if !bytes.Equal(out.Bytes(), raw[:10]) {
					t.Fatal("partial read does not match original")
				}

				out.Reset()
				_, err = io.CopyN(&out, zr, 10)
				if err != nil {
					t.Fatal(err)
				}

				if !bytes.Equal(out.Bytes(), raw[10:20]) {
					t.Fatal("after seek, partial read does not match original")
				}
			})
		}
	}
}

// TestReaderLegacyBlockSizes reads hand-built legacy frames of one block. A
// compressed block may be larger than 8MB, as lz4 -l writes for
// incompressible data; an uncompressed one, which only older versions of
// this package wrote, must fit in 8MB.
func TestReaderLegacyBlockSizes(t *testing.T) {
	src := make([]byte, 8<<20)
	_, _ = rand.New(rand.NewSource(156)).Read(src)
	var c lz4.Compressor
	compressed := make([]byte, lz4.CompressBlockBound(len(src)))
	n, err := c.CompressBlock(src, compressed)
	if err != nil {
		t.Fatal(err)
	}
	compressed = compressed[:n]
	if n <= len(src) {
		t.Fatalf("random block compressed to %d bytes; want more than %d", n, len(src))
	}

	const uncompressed = 1 << 31
	tests := []struct {
		name   string
		header uint32
		data   []byte
		want   []byte // nil for an error
	}{
		{"compressed past 8MB", uint32(n), compressed, src},
		{"uncompressed 8MB", uncompressed | uint32(len(src)), src, src},
		{"uncompressed past 8MB", uncompressed | uint32(n), compressed, nil},
	}
	reads := []struct {
		name string
		read func(io.Reader) ([]byte, error)
	}{
		{"Read", io.ReadAll},
		{"WriteTo", func(r io.Reader) ([]byte, error) {
			var buf bytes.Buffer
			_, err := r.(io.WriterTo).WriteTo(&buf)
			return buf.Bytes(), err
		}},
	}
	for _, tt := range tests {
		for _, rd := range reads {
			for _, opts := range [][]lz4.Option{nil, _o(lz4.ConcurrencyOption(4))} {
				t.Run(fmt.Sprintf("%s/%s/%v", tt.name, rd.name, opts), func(t *testing.T) {
					frame := binary.LittleEndian.AppendUint32(nil, 0x184C2102)
					frame = binary.LittleEndian.AppendUint32(frame, tt.header)
					frame = append(frame, tt.data...)
					zr := lz4.NewReader(bytes.NewReader(frame))
					if err := zr.Apply(opts...); err != nil {
						t.Fatal(err)
					}
					got, err := rd.read(zr)
					if tt.want == nil {
						if err == nil {
							t.Fatalf("got %d bytes and no error", len(got))
						}
						return
					}
					if err != nil {
						t.Fatal(err)
					}
					if !bytes.Equal(got, tt.want) {
						t.Fatalf("got %d bytes; want %d", len(got), len(tt.want))
					}
				})
			}
		}
	}
}

func TestUncompressBadBlock(t *testing.T) {
	f, err := os.Open("testdata/malformed.block.lz4")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	zr := lz4.NewReader(f)
	if err := zr.Apply(lz4.ConcurrencyOption(4)); err != nil {
		t.Fatal(err)
	}
	_, err = io.ReadAll(zr)
	if err == nil || !strings.Contains(err.Error(), "invalid block checksum") {
		t.Error("bad block is not detected")
	}
}

func TestValidFrameHeader(t *testing.T) {
	for _, tt := range []struct {
		name    string
		inBytes []byte
		want    bool
		errNil  bool
	}{
		{
			name:    "It is a LZ4",
			inBytes: []byte{4, 34, 77, 24, 96, 112, 115, 113, 199, 14, 0, 194, 48, 55, 48, 55, 48, 49, 48, 48, 48, 48, 48, 48, 8, 0, 67, 52, 49, 101, 100, 16, 0, 12, 2, 0, 139, 49, 51, 53, 102, 48, 51, 56, 98, 23, 0, 15, 2, 0, 14, 20, 50, 33, 0, 41, 46, 0, 112, 0, 31, 50, 112, 0},
			want:    true,
			errNil:  true,
		},
		{
			name:    "Not a LZ4",
			inBytes: []byte("I am not a lz4 header"),
			want:    false,
			errNil:  true,
		},
		{
			name:    "It is a legacy lz4",
			inBytes: []byte{2, 33, 76, 24, 191, 4, 0, 0, 240, 18, 32, 32, 70, 111, 117, 114, 32, 115, 99, 111, 114, 101, 32, 97, 110, 100, 32, 115, 101, 118, 101, 110, 32, 121, 101, 97, 114, 115, 32, 97, 103, 111, 32, 30, 0, 240, 39, 102, 97, 116, 104, 101, 114, 115, 32, 98, 114, 111, 117, 103, 104, 116, 32, 102},
			want:    true,
			errNil:  true,
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			got, err := lz4.ValidFrameHeader(tt.inBytes)
			if err != nil {
				if tt.errNil {
					t.Errorf("ValidFrameHeader(bytes.NewReader(%v)) returned error %v, want nil", tt.inBytes, err)
				}
				return
			}
			if got != tt.want {
				t.Errorf("ValidFrameHeader(bytes.NewReader(%v)) returned %t, want %t", tt.inBytes, got, tt.want)
			}
		})
	}
}

func TestReader_WriteTo(t *testing.T) {
	data := pg1661LZ4
	buf := new(bytes.Buffer)
	src := bytes.NewReader(data)
	zr := lz4.NewReader(src)

	// Read header only
	n, err := zr.Read(nil)
	if err != nil {
		t.Fatalf("error reading header: %v", err)
	}
	if n != 0 {
		t.Fatalf("expecting zero byte read, got %d bytes", n)
	}

	n64, err := zr.WriteTo(buf)
	if err != nil {
		t.Fatalf("error during WriteTo: %v", err)
	}
	if n64 != int64(len(pg1661)) {
		t.Fatalf("expecting to read %d bytes, got %d", len(pg1661), n64)
	}

	if !reflect.DeepEqual(buf.Bytes(), pg1661) {
		t.Fatal("result does not match original")
	}
}

// io.EOF from Read is not an error for an io.Copy after it.
func TestReader_WriteToAfterReadEOF(t *testing.T) {
	frame := writeFrame(t, []byte("hello"))
	for _, concurrency := range []int{1, 4} {
		zr := lz4.NewReader(bytes.NewReader(frame))
		if err := zr.Apply(lz4.ConcurrencyOption(concurrency)); err != nil {
			t.Fatal(err)
		}
		if data, err := io.ReadAll(zr); string(data) != "hello" || err != nil {
			t.Fatalf("concurrency %d: ReadAll = %q, %v; want hello", concurrency, data, err)
		}
		if n, err := io.Copy(io.Discard, zr); n != 0 || err != nil {
			t.Fatalf("concurrency %d: Copy after EOF = %d, %v; want 0, nil", concurrency, n, err)
		}
	}
}

// Read returns what the source has, without reading on to fill its buffer: a
// source that stays open after a Flush would block it.
func TestReader_ReadAfterFlush(t *testing.T) {
	var src bytes.Buffer
	zw := lz4.NewWriter(&src)
	if err := zw.Apply(lz4.ConcurrencyOption(1)); err != nil {
		t.Fatal(err)
	}
	messages := []string{"hello", "world!"}
	for _, m := range messages {
		if _, err := zw.Write([]byte(m)); err != nil {
			t.Fatal(err)
		}
		if err := zw.Flush(); err != nil {
			t.Fatal(err)
		}
	}
	readOn := errors.New("read past the flushed data")
	for _, concurrency := range []int{1, 4} {
		for _, size := range []int{512, 8 << 20} { // through a buffer, and directly
			zr := lz4.NewReader(io.MultiReader(bytes.NewReader(src.Bytes()), iotest.ErrReader(readOn)))
			if err := zr.Apply(lz4.ConcurrencyOption(concurrency)); err != nil {
				t.Fatal(err)
			}
			buf := make([]byte, size)
			for _, m := range messages {
				if n, err := zr.Read(buf); string(buf[:n]) != m || err != nil {
					t.Fatalf("concurrency %d, size %d: Read = %q, %v; want %q", concurrency, size, buf[:n], err, m)
				}
			}
			if n, err := zr.Read(buf); n != 0 || !errors.Is(err, readOn) {
				t.Fatalf("concurrency %d, size %d: last Read = %d, %v; want 0, %v", concurrency, size, n, err, readOn)
			}
		}
	}
}

// A Reader in the middle of a short frame must not hold buffers for whole
// blocks.
func TestReaderShortFrameMemory(t *testing.T) {
	for _, legacy := range []bool{false, true} {
		t.Run(fmt.Sprintf("legacy=%v", legacy), func(t *testing.T) {
			frame := writeFrame(t, []byte("short"), lz4.LegacyOption(legacy))
			readers := make([]*lz4.Reader, 32)
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			for i := range readers {
				readers[i] = lz4.NewReader(bytes.NewReader(frame))
				if _, err := readers[i].Read(make([]byte, 1)); err != nil {
					t.Fatal(err)
				}
			}
			runtime.ReadMemStats(&after)
			runtime.KeepAlive(readers)
			if each := (after.TotalAlloc - before.TotalAlloc) / uint64(len(readers)); each > 1<<20 {
				t.Errorf("each Reader of a %d-byte frame allocated %d KiB", len(frame), each>>10)
			}
		})
	}
}

func TestReader_ReadAfterLegacyWriteTo(t *testing.T) {
	const payload = "legacy frame"
	frame := writeFrame(t, []byte(payload), lz4.LegacyOption(true))
	zr := lz4.NewReader(bytes.NewReader(frame))
	if n, err := io.Copy(io.Discard, zr); n != int64(len(payload)) || err != nil {
		t.Fatalf("Copy = %d, %v; want %d, nil", n, err, len(payload))
	}
	for range 2 {
		if n, err := zr.Read(make([]byte, 1)); n != 0 || err != io.EOF {
			t.Fatalf("Read after Copy = %d, %v; want 0, EOF", n, err)
		}
	}
	if n, err := io.Copy(io.Discard, zr); n != 0 || err != nil {
		t.Fatalf("Copy after EOF = %d, %v; want 0, nil", n, err)
	}
	zr.Reset(bytes.NewReader(frame))
	if data, err := io.ReadAll(zr); string(data) != payload || err != nil {
		t.Fatalf("ReadAll after Reset = %q, %v", data, err)
	}
}

func TestReader_WriteToResetAfterDestinationError(t *testing.T) {
	compressed := writeFrame(t, pg1661, lz4.BlockSizeOption(lz4.Block64Kb))
	for _, concurrency := range []int{1, 2, 4} {
		for _, prefix := range []int{0, 17} {
			for _, limit := range []int{0, 23, 65536 + 23} {
				t.Run(fmt.Sprintf("concurrency=%d/prefix=%d/limit=%d", concurrency, prefix, limit), func(t *testing.T) {
					zr := lz4.NewReader(bytes.NewReader(compressed))
					if err := zr.Apply(lz4.ConcurrencyOption(concurrency)); err != nil {
						t.Fatal(err)
					}
					if _, err := io.ReadFull(zr, make([]byte, prefix)); err != nil {
						t.Fatal(err)
					}
					destination := brokenWriter(limit)
					if n, err := zr.WriteTo(&destination); n != int64(limit) || err == nil || err.Error() != "broken" {
						t.Fatalf("WriteTo = %d, %v; want %d, broken", n, err, limit)
					}
					zr.Reset(bytes.NewReader(compressed))
					var out bytes.Buffer
					if n, err := zr.WriteTo(&out); n != int64(len(pg1661)) || err != nil {
						t.Fatalf("WriteTo after Reset = %d, %v", n, err)
					}
					if !bytes.Equal(out.Bytes(), pg1661) {
						t.Fatal("WriteTo after Reset differs from input")
					}
				})
			}
		}
	}
}

// seenWriter keeps every buffer it is given, which io.Writer forbids, so that
// a buffer Reader.WriteTo hands it twice is detectable.
type seenWriter struct {
	seen    map[*byte]bool
	reused  bool
	written int
}

func (w *seenWriter) Write(p []byte) (int, error) {
	if len(p) > 0 {
		if w.seen[&p[0]] {
			w.reused = true
		}
		w.seen[&p[0]] = true
	}
	w.written += len(p)
	return len(p), nil
}

func TestReader_WriteToConcurrentRecyclesBlocks(t *testing.T) {
	raw := bytes.Repeat(pg1661, 4)
	compressed := writeFrame(t, raw, lz4.BlockSizeOption(lz4.Block64Kb))
	zr := lz4.NewReader(bytes.NewReader(compressed))
	if err := zr.Apply(lz4.ConcurrencyOption(4)); err != nil {
		t.Fatal(err)
	}
	w := &seenWriter{seen: map[*byte]bool{}}
	if _, err := zr.WriteTo(w); err != nil {
		t.Fatal(err)
	}
	if w.written != len(raw) {
		t.Fatalf("wrote %d bytes, want %d", w.written, len(raw))
	}
	// Some Puts are dropped under -race, but not all of about 40.
	if !w.reused {
		t.Errorf("no block buffer reused across %d writes", len(w.seen))
	}
}

// With concurrency, a Reader decodes linked blocks ahead. It still returns each
// block without waiting for the next, reports each once, and does not return
// from Reset while it uses the source.
func TestReaderLinkedConcurrent(t *testing.T) {
	_, data := linkedData(100000)
	const block = 10000
	frame := linkedFrame(t, bd64K, nil, data, block)
	first := linkedFrame(t, bd64K, nil, data[:block], block)
	src := &gatedSource{r: bytes.NewReader(frame), gateAt: int64(len(first) - 4), gate: make(chan struct{})}
	var reported []int
	zr := lz4.NewReader(src)
	if err := zr.Apply(lz4.ConcurrencyOption(4), lz4.OnBlockDoneOption(func(n int) { reported = append(reported, n) })); err != nil {
		t.Fatal(err)
	}
	buf := make([]byte, len(data))
	if n, err := zr.Read(buf); n != block || err != nil {
		t.Fatalf("Read = %d, %v with one block in the source; want %d", n, err, block)
	}
	for i := 0; !src.waiting.Load(); i++ {
		if i == 500 {
			t.Fatal("no read-ahead")
		}
		time.Sleep(10 * time.Millisecond)
	}
	reset := make(chan struct{})
	go func() {
		zr.Reset(bytes.NewReader(frame))
		close(reset)
	}()
	select {
	case <-reset:
		t.Fatal("Reset returned while a read of the source was in progress")
	case <-time.After(20 * time.Millisecond):
	}
	close(src.gate)
	<-reset

	reported = nil
	if n, err := io.ReadFull(zr, buf[:block/2]); err != nil {
		t.Fatal(n, err)
	}
	var out bytes.Buffer
	if _, err := zr.WriteTo(&out); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(append(buf[:block/2], out.Bytes()...), data) {
		t.Fatal("output differs")
	}
	want := []int{block / 2, block / 2}
	for n := block; n < len(data); n += block {
		want = append(want, block)
	}
	if !slices.Equal(reported, want) {
		t.Fatalf("reported blocks of %d; want %d", reported, want)
	}
}

// Large linked blocks are read without concurrency, but the frames after them,
// in the same source or after Reset, are read with it again.
func TestReaderConcurrentAfterLinkedFrame(t *testing.T) {
	_, raw := linkedData(400000)
	linked := linkedFrame(t, bd4M, nil, raw, 100000)
	const blocks = 4
	frame := writeFrame(t, make([]byte, blocks*lz4.Block64Kb), lz4.BlockSizeOption(lz4.Block64Kb))
	for _, reset := range []bool{false, true} {
		t.Run(fmt.Sprintf("reset=%v", reset), func(t *testing.T) {
			// The gate is at the end of frame, which only a Reader that reads
			// ahead gets to while its first block is being read.
			src := &gatedSource{r: bytes.NewReader(append(bytes.Clone(linked), frame...)), gate: make(chan struct{})}
			src.gateAt = src.r.Size() - 8 // the end mark and the checksum
			zr := lz4.NewReader(src)
			if reset {
				zr.Reset(bytes.NewReader(linked))
			}
			if err := zr.Apply(lz4.ConcurrencyOption(4)); err != nil {
				t.Fatal(err)
			}
			if _, err := io.ReadFull(zr, make([]byte, len(raw))); err != nil {
				t.Fatal(err)
			}
			if reset {
				src.r = bytes.NewReader(frame)
				src.gateAt = src.r.Size() - 8
				zr.Reset(src)
			}
			if _, err := io.ReadFull(zr, make([]byte, 1)); err != nil {
				t.Fatal(err)
			}
			for i := 0; !src.waiting.Load(); i++ {
				if i == 500 {
					t.Fatal("no read-ahead")
				}
				time.Sleep(10 * time.Millisecond)
			}
			close(src.gate)
			if n, err := io.Copy(io.Discard, zr); n != int64(blocks*lz4.Block64Kb)-1 || err != nil {
				t.Fatalf("read %d, %v", n, err)
			}
		})
	}
}

// gatedSource blocks reads at gateAt until gate is closed.
type gatedSource struct {
	r       *bytes.Reader
	gateAt  int64
	gate    chan struct{}
	waiting atomic.Bool
}

func (s *gatedSource) Read(p []byte) (int, error) {
	off := s.r.Size() - int64(s.r.Len())
	if off >= s.gateAt {
		s.waiting.Store(true)
		<-s.gate
	} else if rest := s.gateAt - off; int64(len(p)) > rest {
		p = p[:rest]
	}
	return s.r.Read(p)
}

func TestReaderConcurrentStopsReadingSource(t *testing.T) {
	var hdr bytes.Buffer
	zw := lz4.NewWriter(&hdr)
	if err := zw.Apply(lz4.BlockSizeOption(lz4.Block64Kb), lz4.ChecksumOption(false)); err != nil {
		t.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	stored := func(n int) []byte {
		b := binary.LittleEndian.AppendUint32(nil, uint32(n)|1<<31)
		return append(b, bytes.Repeat([]byte("a"), n)...)
	}
	frame := append([]byte(nil), hdr.Bytes()[:hdr.Len()-4]...) // without the end mark
	frame = append(frame, stored(100)...)
	// Two blocks that decode to nothing, then one that fails to decode.
	frame = append(frame, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0x10)
	gateAt := len(frame)
	frame = append(frame, stored(100)...)
	frame = append(frame, 0, 0, 0, 0)

	for _, tc := range []struct {
		name string
		call func(zr *lz4.Reader) error
	}{
		{"Read", func(zr *lz4.Reader) error { _, err := io.ReadAll(zr); return err }},
		{"WriteTo", func(zr *lz4.Reader) error { _, err := zr.WriteTo(io.Discard); return err }},
		{"WriteTo/broken", func(zr *lz4.Reader) error {
			var w brokenWriter
			_, err := zr.WriteTo(&w)
			return err
		}},
		{"Reset", func(zr *lz4.Reader) error {
			zr.Reset(bytes.NewReader(nil))
			return errors.New("broken")
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			// The read-ahead stops once a block fails to decode, which can
			// happen before it reads past the bad block; start over then.
			var src *gatedSource
			var zr *lz4.Reader
			for attempt := 0; ; attempt++ {
				if attempt == 50 {
					t.Fatal("the read-ahead did not reach the gate")
				}
				src = &gatedSource{r: bytes.NewReader(frame), gateAt: int64(gateAt), gate: make(chan struct{})}
				zr = lz4.NewReader(src)
				if err := zr.Apply(lz4.ConcurrencyOption(4)); err != nil {
					t.Fatal(err)
				}
				if _, err := zr.Read(make([]byte, 1)); err != nil {
					t.Fatal(err)
				}
				deadline := time.Now().Add(100 * time.Millisecond)
				for !src.waiting.Load() && time.Now().Before(deadline) {
					time.Sleep(time.Millisecond)
				}
				if src.waiting.Load() {
					break
				}
				close(src.gate) // Reset waits for a read-ahead that is only slow
				zr.Reset(bytes.NewReader(nil))
			}
			// Let the worker for the bad block fail first.
			time.Sleep(10 * time.Millisecond)
			returned := make(chan struct{})
			var err error
			go func() {
				err = tc.call(zr)
				close(returned)
			}()
			select {
			case <-returned:
				t.Error("returned while a read of the source was in progress")
			case <-time.After(20 * time.Millisecond):
			}
			close(src.gate)
			select {
			case <-returned:
				if err == nil {
					t.Error("no error from a frame with a bad block")
				}
			case <-time.After(5 * time.Second):
				t.Fatal("did not return once the source read completed")
			}
		})
	}
}

func TestReader_WriteToAfterPartialRead(t *testing.T) {
	for _, conc := range []int{1, 4} {
		zr := lz4.NewReader(bytes.NewReader(pg1661LZ4))
		zr.Apply(lz4.ConcurrencyOption(conc))

		const prefix = 10
		if _, err := io.ReadFull(zr, make([]byte, prefix)); err != nil {
			t.Fatalf("concurrency=%d: %v", conc, err)
		}

		buf := new(bytes.Buffer)
		n, err := zr.WriteTo(buf)
		if err != nil {
			t.Fatalf("concurrency=%d: %v", conc, err)
		}
		if want := int64(len(pg1661) - prefix); n != want {
			t.Fatalf("concurrency=%d: expecting to write %d bytes, got %d", conc, want, n)
		}
		if !reflect.DeepEqual(buf.Bytes(), pg1661[prefix:]) {
			t.Fatalf("concurrency=%d: result does not match original", conc)
		}
	}
}

// WriteTo must write out every frame of a stream, including frames whose
// block size is larger than the first frame's.
func TestReader_WriteToMultipleFrames(t *testing.T) {
	small := bytes.Repeat([]byte("abc"), 100)
	big := bytes.Repeat([]byte("0123456789abcdef-"), 6000)

	for _, tc := range []struct {
		name   string
		frames [][]lz4.Option
	}{
		{"64K then 64K", [][]lz4.Option{
			_o(lz4.BlockSizeOption(lz4.Block64Kb)),
			_o(lz4.BlockSizeOption(lz4.Block64Kb)),
		}},
		{"4M then 64K", [][]lz4.Option{
			_o(lz4.BlockSizeOption(lz4.Block4Mb)),
			_o(lz4.BlockSizeOption(lz4.Block64Kb)),
		}},
		{"64K then 4M", [][]lz4.Option{
			_o(lz4.BlockSizeOption(lz4.Block64Kb)),
			_o(lz4.BlockSizeOption(lz4.Block4Mb)),
		}},
		{"256K then 1M then 64K", [][]lz4.Option{
			_o(lz4.BlockSizeOption(lz4.Block256Kb)),
			_o(lz4.BlockSizeOption(lz4.Block1Mb)),
			_o(lz4.BlockSizeOption(lz4.Block64Kb)),
		}},
		{"64K then legacy", [][]lz4.Option{
			_o(lz4.BlockSizeOption(lz4.Block64Kb)),
			_o(lz4.LegacyOption(true)),
		}},
	} {
		// Frames alternate between small and big contents.
		var stream, want []byte
		for i, opts := range tc.frames {
			in := small
			if i%2 == 1 {
				in = big
			}
			var buf bytes.Buffer
			zw := lz4.NewWriter(&buf)
			if err := zw.Apply(opts...); err != nil {
				t.Fatal(err)
			}
			if _, err := zw.Write(in); err != nil {
				t.Fatal(err)
			}
			if err := zw.Close(); err != nil {
				t.Fatal(err)
			}
			stream = append(stream, buf.Bytes()...)
			want = append(want, in...)
		}

		for _, conc := range []int{1, 4} {
			t.Run(fmt.Sprintf("%s concurrency=%d", tc.name, conc), func(t *testing.T) {
				zr := lz4.NewReader(bytes.NewReader(stream))
				if err := zr.Apply(lz4.ConcurrencyOption(conc)); err != nil {
					t.Fatal(err)
				}
				all, err := io.ReadAll(zr)
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(all, want) {
					t.Fatalf("Read: got %d bytes, want %d", len(all), len(want))
				}

				var done int
				zr = lz4.NewReader(bytes.NewReader(stream))
				if err := zr.Apply(lz4.ConcurrencyOption(conc), lz4.OnBlockDoneOption(func(n int) { done += n })); err != nil {
					t.Fatal(err)
				}
				buf := new(bytes.Buffer)
				n, err := zr.WriteTo(buf)
				if err != nil {
					t.Fatal(err)
				}
				if n != int64(buf.Len()) {
					t.Fatalf("WriteTo: reported %d bytes, wrote %d", n, buf.Len())
				}
				if !bytes.Equal(buf.Bytes(), want) {
					t.Fatalf("WriteTo: got %d bytes, want %d", buf.Len(), len(want))
				}
				if done != len(want) {
					t.Fatalf("WriteTo: OnBlockDone got %d bytes, want %d", done, len(want))
				}
			})
		}
	}
}

// A frame with dependent blocks turns off concurrency: WriteTo must still
// write it out when it follows a frame read concurrently.
func TestReader_WriteToConcurrentThenLinkedFrame(t *testing.T) {
	linked := mustLoadFile("testdata/Mark.Twain-Tom.Sawyer_linked.txt.lz4")
	linkedRaw, err := io.ReadAll(lz4.NewReader(bytes.NewReader(linked)))
	if err != nil {
		t.Fatal(err)
	}

	first := []byte("an independent frame read concurrently")
	var buf bytes.Buffer
	zw := lz4.NewWriter(&buf)
	if _, err := zw.Write(first); err != nil {
		t.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	stream := append(buf.Bytes(), linked...)
	want := append(first, linkedRaw...)

	zr := lz4.NewReader(bytes.NewReader(stream))
	if err := zr.Apply(lz4.ConcurrencyOption(4)); err != nil {
		t.Fatal(err)
	}
	out := new(bytes.Buffer)
	n, err := zr.WriteTo(out)
	if err != nil {
		t.Fatal(err)
	}
	if n != int64(out.Len()) {
		t.Fatalf("reported %d bytes, wrote %d", n, out.Len())
	}
	if !bytes.Equal(out.Bytes(), want) {
		t.Fatalf("got %d bytes, want %d", out.Len(), len(want))
	}
}

// TestReader_DirectModeStaleData verifies that a zero-length uncompressed block
// in direct mode does not cause stale pool data to be returned. Before the fix,
// r.data was not cleared after a direct-mode decompress, so a subsequent
// zero-length block would copy stale data from r.data.
func TestReader_DirectModeStaleData(t *testing.T) {
	// Build a minimal LZ4 frame containing:
	//   1. A normal uncompressed block with known data
	//   2. A zero-length uncompressed block (0x80000000)
	//   3. End-of-stream marker (0x00000000)
	//
	// First, compress real data to get a valid frame, then append the
	// zero-length block before the end marker.
	payload := []byte("hello, world! this is test data for direct mode stale check.")
	var compressed bytes.Buffer
	zw := lz4.NewWriter(&compressed)
	if err := zw.Apply(lz4.ConcurrencyOption(-1), lz4.ChecksumOption(false)); err != nil {
		t.Fatal(err)
	}
	if _, err := zw.Write(payload); err != nil {
		t.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}

	// The frame ends with: [end mark: 00 00 00 00].
	// Insert a zero-length uncompressed block (0x80000000) before the end mark.
	raw := compressed.Bytes()
	endMark := raw[len(raw)-4:] // last 4 bytes = end mark
	prefix := raw[:len(raw)-4]  // everything before end mark
	var frame bytes.Buffer
	frame.Write(prefix)
	frame.Write([]byte{0x00, 0x00, 0x00, 0x80}) // zero-length uncompressed block
	frame.Write(endMark)                        // end mark

	// Read with a large buffer to force the direct path (buf >= block size)
	// and concurrency=1. The zero-length block triggers the bn==0 fallback
	// in Reader.Read, which would copy stale r.data if the fix is missing.
	zr := lz4.NewReader(&frame)
	if err := zr.Apply(lz4.ConcurrencyOption(-1)); err != nil {
		t.Fatal(err)
	}
	var result bytes.Buffer
	buf := make([]byte, 64*1024) // >= default block size (64KB)
	for {
		n, readErr := zr.Read(buf)
		if n > 0 {
			result.Write(buf[:n])
		}
		if readErr == io.EOF {
			break
		}
		if readErr != nil {
			t.Fatal(readErr)
		}
	}
	if !bytes.Equal(result.Bytes(), payload) {
		t.Fatalf("decompressed data mismatch: got %d bytes %q, want %d bytes %q",
			result.Len(), result.Bytes(), len(payload), payload)
	}
}

// Ensure a Reset mid-stream does not leak the goroutines and buffers of the
// abandoned read if concurrency is > 1.
func TestReaderConcurrentResetMidStream(t *testing.T) {
	in := bytes.Repeat([]byte("payload "), 500000)
	var buf bytes.Buffer
	zw := lz4.NewWriter(&buf)
	if err := zw.Apply(lz4.BlockSizeOption(lz4.Block64Kb)); err != nil {
		t.Fatal(err)
	}
	if _, err := zw.Write(in); err != nil {
		t.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	t.Run("independent", func(t *testing.T) { testResetMidStream(t, in, buf.Bytes()) })
	t.Run("linked", func(t *testing.T) { testResetMidStream(t, in, linkedFrame(t, bd64K, nil, in, 64<<10)) })
}

func testResetMidStream(t *testing.T, in, compressed []byte) {
	before := runtime.NumGoroutine()
	zr := lz4.NewReader(nil)
	if err := zr.Apply(lz4.ConcurrencyOption(4)); err != nil {
		t.Fatal(err)
	}
	for range 20 {
		zr.Reset(bytes.NewReader(compressed))
		if _, err := io.ReadFull(zr, make([]byte, 100)); err != nil {
			t.Fatal(err)
		}
	}
	zr.Reset(nil)
	for deadline := time.Now().Add(5 * time.Second); runtime.NumGoroutine() > before && time.Now().Before(deadline); {
		time.Sleep(time.Millisecond)
	}
	if n := runtime.NumGoroutine(); n > before {
		t.Fatalf("%d goroutines leaked by mid-stream resets", n-before)
	}

	zr.Reset(bytes.NewReader(compressed))
	out, err := io.ReadAll(zr)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(out, in) {
		t.Fatal("output mismatch after resets")
	}
}

// A destination that accepts fewer bytes than WriteTo gives it without an
// error must fail the Reader, not report a copy that silently lacks them.
func TestReaderWriteToShortWrite(t *testing.T) {
	src := bytes.Repeat([]byte("abcdefghij"), 10000)
	for _, concurrency := range []int{1, 2, 4} {
		t.Run(fmt.Sprintf("concurrency=%d", concurrency), func(t *testing.T) {
			testReaderWriteToShortWrite(t, concurrency, src)
		})
	}
}

func testReaderWriteToShortWrite(t *testing.T, concurrency int, src []byte) {
	frame := writeFrame(t, src, lz4.BlockSizeOption(lz4.Block64Kb))
	newReader := func() *lz4.Reader {
		zr := lz4.NewReader(bytes.NewReader(frame))
		if err := zr.Apply(lz4.ConcurrencyOption(concurrency)); err != nil {
			t.Fatal(err)
		}
		return zr
	}
	// Count the writes WriteTo makes to a destination that accepts everything,
	// so that each one is truncated in turn.
	cw := &countWriter{}
	n, err := io.Copy(cw, newReader())
	if err != nil {
		t.Fatal(err)
	}
	if n != int64(len(src)) {
		t.Fatalf("copied %d bytes, want %d", n, len(src))
	}
	if cw.writes < 2 {
		t.Fatalf("got %d writes for %d bytes, want at least 2 blocks", cw.writes, len(src))
	}
	for failAt := 1; failAt <= cw.writes; failAt++ {
		n, err := io.Copy(&shortWriteWriter{failAt: failAt}, newReader())
		if !errors.Is(err, io.ErrShortWrite) {
			t.Fatalf("write %d of %d truncated: got %v, want io.ErrShortWrite", failAt, cw.writes, err)
		}
		if n >= int64(len(src)) {
			t.Fatalf("write %d of %d truncated: copied %d bytes of %d", failAt, cw.writes, n, len(src))
		}
	}
}

// A Read that leaves part of a block unconsumed makes WriteTo hand that
// remainder to the destination first, before it reads a block.
func TestReaderWriteToShortWritePartialBlock(t *testing.T) {
	src := bytes.Repeat([]byte("abcdefghij"), 10000)
	frame := writeFrame(t, src, lz4.BlockSizeOption(lz4.Block64Kb))
	zr := lz4.NewReader(bytes.NewReader(frame))
	if _, err := io.ReadFull(zr, make([]byte, 10)); err != nil {
		t.Fatal(err)
	}
	// The first write is the rest of the block, one byte short.
	want := int64(lz4.Block64Kb) - 10 - 1
	n, err := zr.WriteTo(&shortWriteWriter{failAt: 1})
	if !errors.Is(err, io.ErrShortWrite) {
		t.Fatalf("WriteTo to a truncating destination: got %v, want io.ErrShortWrite", err)
	}
	if n != want {
		t.Errorf("WriteTo returned %d bytes, want %d", n, want)
	}
}
