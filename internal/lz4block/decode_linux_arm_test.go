package lz4block

import (
	"bytes"
	"reflect"
	"syscall"
	"testing"
	"unsafe"
)

// The decoder takes a match below the start of dst to be in the dictionary, so
// it must compare addresses as unsigned: here dst starts below 0x80000000 and
// ends above it.
func TestDecodeDstSpans2GiB(t *testing.T) {
	const (
		start = 0x7FFF8000
		size  = 0x10000
		// Never replace an existing mapping. Older kernels may ignore this
		// flag and return a different address.
		mapFixedNoReplace = 0x100000
	)
	addr, _, errno := syscall.Syscall6(syscall.SYS_MMAP2, start, size,
		syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_ANON|syscall.MAP_PRIVATE|mapFixedNoReplace, ^uintptr(0), 0)
	if errno != 0 {
		t.Skipf("cannot map %#x: %v", start, errno)
	}
	defer func() { _, _, _ = syscall.Syscall(syscall.SYS_MUNMAP, addr, size, 0) }()
	if addr != start {
		t.Skipf("cannot map %#x: got %#x", start, addr)
	}
	var dst []byte
	header := (*reflect.SliceHeader)(unsafe.Pointer(&dst))
	header.Data, header.Len, header.Cap = addr, size, size

	want := []byte("0123456789abcdef")
	block := appendSeq(nil, want, 16, 256)
	for want = bytes.Repeat(want, 17); len(want) < size-512; want = append(want, want[:256]...) {
		block = appendSeq(block, nil, 16, 256)
	}
	block = appendSeq(block, []byte("last literals"), 0, 0)
	want = append(want, "last literals"...)

	for _, dict := range [][]byte{bytes.Repeat([]byte("D"), 1<<10), nil} {
		n := decodeBlock(dst, block, dict)
		if n != len(want) || !bytes.Equal(dst[:n], want) {
			t.Fatalf("dictionary of %d bytes: decodeBlock = %d, want %d and equal data", len(dict), n, len(want))
		}
	}
}
