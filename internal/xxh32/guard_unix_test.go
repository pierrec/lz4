//go:build linux || darwin

package xxh32

import (
	"math/rand"
	"syscall"
	"testing"
)

// TestGuardPages hashes inputs that start right after an inaccessible page or
// end right before one, so that a read outside of them faults.
func TestGuardPages(t *testing.T) {
	page := syscall.Getpagesize()
	mem, err := syscall.Mmap(-1, 0, 3*page, syscall.PROT_READ|syscall.PROT_WRITE, syscall.MAP_ANON|syscall.MAP_PRIVATE)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = syscall.Munmap(mem) }()
	in := mem[page : 2*page]
	rand.New(rand.NewSource(1)).Read(in)
	for _, guard := range [][]byte{mem[:page], mem[2*page:]} {
		if err := syscall.Mprotect(guard, syscall.PROT_NONE); err != nil {
			t.Fatal(err)
		}
	}
	buf := &new(XXHZero).buf // aligned, as update needs it on arm
	for n := range 513 {
		for _, b := range [][]byte{in[:n:n], in[page-n:]} {
			if got, want := ChecksumZero(b), checksumZeroGo(b); got != want {
				t.Fatalf("len=%d: asm %08x != go %08x", n, got, want)
			}
			vAsm := [4]uint32{1, 2, 3, 4}
			vGo := vAsm
			update(&vAsm, buf, b)
			updateGo(&vGo, buf, b)
			if vAsm != vGo {
				t.Fatalf("update of %d bytes: asm %v != go %v", n, vAsm, vGo)
			}
		}
	}
}
