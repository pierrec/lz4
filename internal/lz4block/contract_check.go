//go:build lz4contract && (amd64 || arm64) && gc && !noasm && !nounsafe && !purego

package lz4block

import (
	"encoding/binary"
	"fmt"
	"os"
	"runtime/debug"
	"unsafe"
)

// The lz4contract tag is for tests and fuzzers. With it, the Go code checks,
// before each call into the assembly that proofs/ is about, what the proofs
// assume of the call and do not prove: where things are in memory, as in FPre,
// EAt and HAt in proofs/Lz4/Contract.lean, but not that the stack is apart from
// the buffers. For HC it also checks the numbers, because the proofs leave out
// the tables that initDict makes. contract_nocheck.go is for all other builds.

// violated ends the process, because recoverBlock turns a panic into an error.
func violated(what string, args ...any) {
	fmt.Fprintf(os.Stderr, "lz4contract: %s: %v\n%s", what, args, debug.Stack())
	os.Exit(2)
}

type region struct{ p, n uintptr }

func regionOf[T any](s []T) region {
	return region{uintptr(unsafe.Pointer(unsafe.SliceData(s))), uintptr(len(s)) * unsafe.Sizeof(*new(T))}
}

// checkRegions checks that what the assembly writes is apart from the rest of
// what it is given, and that all of it is at user addresses.
func checkRegions(what string, written []region, read ...region) {
	all := append(written, read...)
	for i, r := range all {
		if r.p+r.n >= 1<<48 {
			violated(what+" address", r)
		}
		for _, w := range written[:min(i, len(written))] {
			if w.n > 0 && r.n > 0 && w.p < r.p+r.n && r.p < w.p+w.n {
				violated(what+" overlap", w, r)
			}
		}
	}
}

func checkDecode(dst, src, dict []byte) {
	d := regionOf(dst)
	if d.n > 0 && d.p < 32 {
		violated("decodeBlock address", d)
	}
	checkRegions("decodeBlock", []region{d}, regionOf(src), regionOf(dict))
}

func checkFast(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32) {
	var use []uint32
	if inUse != nil {
		use = inUse[:]
		// Enc.Vars.At in proofs/Lz4/TCB/Call.lean: both are in one Compressor.
		if uintptr(unsafe.Pointer(inUse))-uintptr(unsafe.Pointer(table)) != 131072 {
			violated("compressBlockChunk layout", unsafe.Pointer(table), unsafe.Pointer(inUse))
		}
	}
	checkRegions("compressBlockChunk", []region{regionOf(dst), regionOf(table[:]), regionOf(use)}, regionOf(src))
}

func checkHC[T hcPosition](t *hcTables[T], src []byte, seqs []hcSeq, from, si, low, sn, longest, depth int) {
	maxLen := 1<<31 - 1
	if unsafe.Sizeof(T(0)) == 2 {
		maxLen = 1 << 16
	}
	if len(src) > maxLen || sn+mfLimit > len(src) || from < 0 || from > si || low < 0 || low > si || si >= sn ||
		longest < minMatch-1 || low+longest+5 > len(src) || depth < 1 ||
		len(seqs) < 1 || longest != minMatch-1 && len(seqs) != 1 {
		violated("hcNext arguments", len(src), from, si, low, sn, longest, depth, len(seqs))
	}
	// Hc.Vars.At in proofs/Lz4/TCB/Call.lean.
	if unsafe.Offsetof(t.hashTable) != 0 || unsafe.Offsetof(t.chainTable) != 65536*unsafe.Sizeof(T(0)) {
		violated("hcNext layout", unsafe.Offsetof(t.hashTable), unsafe.Offsetof(t.chainTable))
	}
	checkRegions("hcNext", []region{regionOf(t.hashTable[:]), regionOf(t.chainTable[:]), regionOf(seqs)}, regionOf(src))

	// The walk through the tables is slow, so it is for the first call of a
	// block and a few others.
	if from != t.start && si%64 != 0 {
		return
	}
	var seen [winSize / 64]uint64
	for h, e := range &t.hashTable {
		p := int(e)
		if p < 0 || p > 0 && p >= from {
			violated("hcNext hash table", h, p, from)
		}
		// unset needs this. The bytes of a dictionary may have changed since
		// their positions were added.
		if p != 0 && t.start == 0 && int(blockHashHC(binary.LittleEndian.Uint32(src[p:]))) != h {
			violated("hcNext hash", h, p)
		}
		for p != 0 {
			i := p & winMask
			if from > p+winSize || seen[i/64]>>(i%64)&1 != 0 {
				break // out of the window, or walked already
			}
			seen[i/64] |= 1 << (i % 64)
			next := int(t.chainTable[i])
			if next < 0 || next >= p {
				violated("hcNext chain", p, next)
			}
			p = next
		}
	}
}
