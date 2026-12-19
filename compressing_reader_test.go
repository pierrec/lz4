package lz4_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"testing"
	"testing/iotest"

	"github.com/pierrec/lz4/v4"
)

func TestCompressingReader(t *testing.T) {
	goldenFiles := []string{
		"testdata/e.txt.gz",
		"testdata/gettysburg.txt.gz",
		"testdata/Mark.Twain-Tom.Sawyer.txt.gz",
		"testdata/Mark.Twain-Tom.Sawyer_long.txt.gz",
		"testdata/pg1661.txt.gz",
		"testdata/pi.txt.gz",
		"testdata/random.data.gz",
		"testdata/repeat.txt.gz",
		"testdata/issue102.data.gz",
	}

	for _, fname := range goldenFiles {
		for _, option := range []lz4.Option{
			lz4.BlockChecksumOption(true),
		} {
			label := fmt.Sprintf("%s/%s", fname, option)
			t.Run(label, func(t *testing.T) {
				fname := fname
				option := option
				t.Parallel()

				raw, err := os.ReadFile(fname)
				if err != nil {
					t.Fatal(err)
				}
				r := io.NopCloser(bytes.NewReader(raw))

				// Compress.
				zcomp := lz4.NewCompressingReader(r)
				if err := zcomp.Apply(option, lz4.CompressionLevelOption(lz4.Level1)); err != nil {
					t.Fatal(err)
				}

				zout, err := io.ReadAll(zcomp)
				if err != nil {
					t.Fatal(err)
				}

				// Uncompress.
				zr := lz4.NewReader(bytes.NewReader(zout))
				out, err := io.ReadAll(zr)
				if err != nil {
					t.Fatal(err)
				}

				// The uncompressed data must be the same as the initial input.
				if got, want := len(out), len(raw); got != want {
					t.Errorf("invalid sizes: got %d; want %d", got, want)
				}

				if !bytes.Equal(out, raw) {
					t.Fatal("uncompressed data does not match original")
				}
			})
		}
	}
}

func TestCompressingReaderSourceUnexpectedEOF(t *testing.T) {
	for _, size := range []int{128, int(lz4.Block64Kb)} {
		t.Run(fmt.Sprint(size), func(t *testing.T) {
			src := make([]byte, size)
			reader := lz4.NewCompressingReader(io.NopCloser(unexpectedEOFReader{bytes.NewReader(src)}))
			if err := reader.Apply(lz4.BlockSizeOption(lz4.Block64Kb)); err != nil {
				t.Fatal(err)
			}
			if _, err := io.ReadAll(reader); err != io.ErrUnexpectedEOF {
				t.Fatalf("ReadAll: got %v, want %v", err, io.ErrUnexpectedEOF)
			}
			if n, err := reader.Read(make([]byte, 16)); n != 0 || err != io.ErrUnexpectedEOF {
				t.Fatalf("subsequent Read = (%d, %v), want (0, %v)", n, err, io.ErrUnexpectedEOF)
			}

			reader.Reset(io.NopCloser(bytes.NewReader(src)))
			got, err := io.ReadAll(reader)
			if err != nil {
				t.Fatalf("ReadAll after Reset: %v", err)
			}
			roundtrip, err := io.ReadAll(lz4.NewReader(bytes.NewReader(got)))
			if err != nil {
				t.Fatalf("decompress after Reset: %v", err)
			}
			if !bytes.Equal(roundtrip, src) {
				t.Fatal("decompressed output after Reset does not match")
			}
		})
	}
}

func TestCompressingReaderSourceErrorPreservesWritten(t *testing.T) {
	// Disable the content checksum trailer so appending the 4-byte LZ4 frame
	// end mark terminates the delivered prefix cleanly for decoding.
	frameEndMark := []byte{0, 0, 0, 0}
	src := bytes.Repeat([]byte("lz4-block-data\n"), 4500) // > Block64Kb

	for _, bufSize := range []int{32, 128 << 10} {
		t.Run(fmt.Sprintf("buf=%d", bufSize), func(t *testing.T) {
			reader := lz4.NewCompressingReader(io.NopCloser(unexpectedEOFReader{bytes.NewReader(src)}))
			if err := reader.Apply(lz4.BlockSizeOption(lz4.Block64Kb), lz4.ChecksumOption(false)); err != nil {
				t.Fatal(err)
			}

			buf := make([]byte, bufSize)
			var prefix []byte
			for {
				n, err := reader.Read(buf)
				prefix = append(prefix, buf[:n]...)
				if err == io.ErrUnexpectedEOF {
					break
				}
				if err != nil {
					t.Fatalf("Read: got %v, want %v", err, io.ErrUnexpectedEOF)
				}
			}

			decoded, err := io.ReadAll(lz4.NewReader(bytes.NewReader(append(prefix, frameEndMark...))))
			if err != nil {
				t.Fatalf("decompress prefix: %v", err)
			}
			if !bytes.Equal(decoded, src[:lz4.Block64Kb]) {
				t.Fatalf("decoded prefix length = %d, want %d", len(decoded), lz4.Block64Kb)
			}
			if n, err := reader.Read(buf); n != 0 || err != io.ErrUnexpectedEOF {
				t.Fatalf("subsequent Read = (%d, %v), want (0, %v)", n, err, io.ErrUnexpectedEOF)
			}
		})
	}
}

func TestCompressingReaderPostEOF(t *testing.T) {
	src := bytes.Repeat([]byte("lz4 reader post-EOF check\n"), 8)
	cr := lz4.NewCompressingReader(io.NopCloser(bytes.NewReader(src)))
	want, err := io.ReadAll(cr)
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	if n, err := cr.Read(make([]byte, 1)); n != 0 || err != io.EOF {
		t.Fatalf("Read after EOF = (%d, %v), want (0, io.EOF)", n, err)
	}
	if err := iotest.TestReader(lz4.NewCompressingReader(io.NopCloser(bytes.NewReader(src))), want); err != nil {
		t.Fatalf("iotest.TestReader: %v", err)
	}
}

func TestCompressingReader_Dictionary(t *testing.T) {
	dict := []byte("schema:id,name,email,timestamp,event,status,metadata,payload,response")
	src := []byte("schema:id=1001,name=Alice,email=alice@example.com,timestamp=1690000000,event=login,status=ok\n" +
		"schema:id=1002,name=Bob,email=bob@example.com,timestamp=1690000001,event=logout,status=ok\n")

	cr := lz4.NewCompressingReader(io.NopCloser(bytes.NewReader(src)))
	if err := cr.Apply(lz4.DictionaryOption(dict)); err != nil {
		t.Fatalf("cr Apply DictionaryOption failed: %v", err)
	}
	compressed, err := io.ReadAll(cr)
	if err != nil {
		t.Fatalf("cr ReadAll failed: %v", err)
	}

	zr := lz4.NewReader(bytes.NewReader(compressed))
	if err := zr.Apply(lz4.DictionaryOption(dict)); err != nil {
		t.Fatalf("zr Apply DictionaryOption failed: %v", err)
	}
	out, err := io.ReadAll(zr)
	if err != nil {
		t.Fatalf("zr ReadAll failed: %v", err)
	}
	if !bytes.Equal(out, src) {
		t.Fatalf("CompressingReader roundtrip mismatch")
	}

	// CCompatFast with a dictionary returns ErrOptionNotApplicable.
	cr2 := lz4.NewCompressingReader(io.NopCloser(bytes.NewReader(src)))
	if err := cr2.Apply(lz4.CompressionLevelOption(lz4.CCompatFast), lz4.DictionaryOption(dict)); !errors.Is(err, lz4.ErrOptionNotApplicable) {
		t.Fatalf("expected ErrOptionNotApplicable, got %v", err)
	}
}
