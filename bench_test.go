package lz4_test

import (
	"bytes"
	"compress/gzip"
	"io"
	"os"
	"strings"
	"sync"
	"testing"

	"github.com/pierrec/lz4/v4"
	"github.com/pierrec/lz4/v4/internal/lz4block"
)

func BenchmarkCompress(b *testing.B) {
	buf := make([]byte, len(pg1661))
	var c lz4.Compressor

	n, _ := c.CompressBlock(pg1661, buf)

	b.ReportAllocs()
	b.ResetTimer()
	b.ReportMetric(float64(n), "outbytes")

	for i := 0; i < b.N; i++ {
		_, _ = c.CompressBlock(pg1661, buf)
	}
}

func BenchmarkCompressRandom(b *testing.B) {
	buf := make([]byte, lz4.CompressBlockBound(len(random)))
	var c lz4.Compressor

	n, _ := c.CompressBlock(random, buf)

	b.ReportAllocs()
	b.SetBytes(int64(len(random)))
	b.ResetTimer()
	b.ReportMetric(float64(n), "outbytes")

	for i := 0; i < b.N; i++ {
		_, _ = c.CompressBlock(random, buf)
	}
}

func BenchmarkCompressHC(b *testing.B) {
	buf := make([]byte, len(pg1661))
	c := lz4.CompressorHC{Level: 16}

	n, _ := c.CompressBlock(pg1661, buf)

	b.ReportAllocs()
	b.ResetTimer()
	b.ReportMetric(float64(n), "outbytes")

	for i := 0; i < b.N; i++ {
		_, _ = c.CompressBlock(pg1661, buf)
	}
}

// benchmarkUncompressBlock measures the block decoder alone: no frame, no checksum.
func benchmarkUncompressBlock(b *testing.B, raw []byte) {
	block := make([]byte, lz4.CompressBlockBound(len(raw)))
	var c lz4.Compressor
	n, err := c.CompressBlock(raw, block)
	if err != nil {
		b.Fatal(err)
	}
	block = block[:n]
	buf := make([]byte, len(raw))

	b.SetBytes(int64(len(raw)))
	b.ReportAllocs()
	b.ResetTimer()

	for i := 0; i < b.N; i++ {
		if _, err := lz4block.UncompressBlock(block, buf, nil); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkUncompress(b *testing.B) { benchmarkUncompressBlock(b, pg1661) }

// Kernel code is mostly literal bytes, so it exercises what text skips
// through the shortcut. This 1 MiB window of vmlinux compresses to 73%.
func BenchmarkUncompressKernelCode(b *testing.B) {
	benchmarkUncompressBlock(b, vmlinux()[8<<20:9<<20])
}

// vmlinux is loaded on first use: it is 45 MB.
var vmlinux = sync.OnceValue(func() []byte {
	return mustLoadFile("testdata/vmlinux_LZ4_19377.gz")
})

func mustLoadFile(f string) []byte {
	var b []byte
	var err error
	if strings.HasSuffix(f, ".gz") {
		b, err = loadGoldenGz(f)
	} else {
		b, err = os.ReadFile(f)
	}
	if err != nil {
		panic(err)
	}
	return b
}

var (
	pg1661            = mustLoadFile("testdata/pg1661.txt.gz")
	digits            = mustLoadFile("testdata/e.txt.gz")
	twain             = mustLoadFile("testdata/Mark.Twain-Tom.Sawyer.txt.gz")
	random            = mustLoadFile("testdata/random.data.gz")
	pg1661LZ4         = mustLoadFile("testdata/pg1661.txt.lz4")
	digitsLZ4         = mustLoadFile("testdata/e.txt.lz4")
	twainLZ4          = mustLoadFile("testdata/Mark.Twain-Tom.Sawyer.txt.lz4")
	twainLinkedLZ4    = mustLoadFile("testdata/Mark.Twain-Tom.Sawyer_linked.txt.lz4")
	randomLZ4         = mustLoadFile("testdata/random.data.lz4")
	randomAppendedLZ4 = mustLoadFile("testdata/random_appended.data.lz4")
)

func benchmarkUncompress(b *testing.B, compressed []byte) {
	r := bytes.NewReader(compressed)
	zr := lz4.NewReader(r)

	// Decompress once to determine the uncompressed size of testfile.
	_, err := io.Copy(io.Discard, zr)
	if err != nil {
		b.Fatal(err)
	}

	b.SetBytes(int64(len(compressed)))
	b.ReportAllocs()
	b.ResetTimer()

	for i := 0; i < b.N; i++ {
		r.Reset(compressed)
		zr.Reset(r)
		_, _ = io.Copy(io.Discard, zr)
	}
}

func BenchmarkUncompressPg1661(b *testing.B) { benchmarkUncompress(b, pg1661LZ4) }
func BenchmarkUncompressDigits(b *testing.B) { benchmarkUncompress(b, digitsLZ4) }
func BenchmarkUncompressTwain(b *testing.B)  { benchmarkUncompress(b, twainLZ4) }
func BenchmarkUncompressRand(b *testing.B)   { benchmarkUncompress(b, randomLZ4) }

// Linked 64KB blocks: each block is decoded with the previous 64KB as its
// dictionary.
func BenchmarkUncompressTwainLinked(b *testing.B) { benchmarkUncompress(b, twainLinkedLZ4) }

func benchmarkCompress(b *testing.B, uncompressed []byte) {
	w := bytes.NewBuffer(nil)
	zw := lz4.NewWriter(w)
	r := bytes.NewReader(uncompressed)

	// Compress once to determine the compressed size of testfile.
	_, err := io.Copy(zw, r)
	if err != nil {
		b.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		b.Fatal(err)
	}

	b.SetBytes(int64(len(uncompressed)))
	b.ReportAllocs()
	b.ResetTimer()
	b.ReportMetric(float64(w.Len()), "outbytes")

	for i := 0; i < b.N; i++ {
		r.Reset(uncompressed)
		zw.Reset(w)
		_, _ = io.Copy(zw, r)
	}
}

func BenchmarkCompressPg1661(b *testing.B) { benchmarkCompress(b, pg1661) }
func BenchmarkCompressDigits(b *testing.B) { benchmarkCompress(b, digits) }
func BenchmarkCompressTwain(b *testing.B)  { benchmarkCompress(b, twain) }
func BenchmarkCompressRand(b *testing.B)   { benchmarkCompress(b, random) }

// Benchmark to check reallocations upon Reset().
// See issue https://github.com/pierrec/lz4/issues/52.
func BenchmarkCompressingReader(b *testing.B) {
	src := mustLoadFile("testdata/gettysburg.txt.gz")
	b.ReportAllocs()
	for n := 0; n < b.N; n++ {
		zr := lz4.NewCompressingReader(io.NopCloser(bytes.NewReader(src)))
		if _, err := io.Copy(io.Discard, zr); err != nil {
			b.Fatal(err)
		}
	}
}

// Small frames are what dictionaries are for, so what a Reader does for each
// frame matters as much as decoding it.
func BenchmarkReaderResetDict(b *testing.B) {
	dict := mustLoadFile("testdata/Mark.Twain-Tom.Sawyer.txt.lz4")[:64<<10]
	var buf bytes.Buffer
	zw := lz4.NewWriter(&buf)
	if err := zw.Apply(lz4.DictionaryOption(dict), lz4.BlockSizeOption(lz4.Block64Kb)); err != nil {
		b.Fatal(err)
	}
	_, _ = zw.Write(dict[1000:1500])
	_ = zw.Close()

	zr := lz4.NewReader(nil)
	if err := zr.Apply(lz4.DictionaryOption(dict)); err != nil {
		b.Fatal(err)
	}
	src := bytes.NewReader(nil)
	out := make([]byte, 512)
	b.ReportAllocs()
	b.ResetTimer()
	for n := 0; n < b.N; n++ {
		src.Reset(buf.Bytes())
		zr.Reset(src)
		if n, err := io.ReadFull(zr, out); n != 500 || err != io.ErrUnexpectedEOF {
			b.Fatal(n, err)
		}
	}
}

func BenchmarkWriterReset(b *testing.B) {
	b.ReportAllocs()

	zw := lz4.NewWriter(nil)
	src := mustLoadFile("testdata/gettysburg.txt.gz")
	var buf bytes.Buffer

	for n := 0; n < b.N; n++ {
		buf.Reset()
		zw.Reset(&buf)

		_, _ = zw.Write(src)
		_ = zw.Close()
	}
}

// Golden files are compressed with gzip.
func loadGolden(t *testing.T, fname string) []byte {
	fname = strings.Replace(fname, ".lz4", ".gz", 1)
	t.Helper()
	b, err := loadGoldenGz(fname)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func loadGoldenGz(fname string) ([]byte, error) {
	file, err := os.Open(fname)
	if err != nil {
		return nil, err
	}
	defer file.Close()
	gzr, err := gzip.NewReader(file)
	if err != nil {
		return nil, err
	}
	buf := bytes.NewBuffer(nil)
	if _, err := io.Copy(buf, gzr); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}
