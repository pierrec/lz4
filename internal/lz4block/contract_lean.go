//go:build lean

//lean:import Lz4.TCB.Encode
//lean:import Lz4.TCB.Go

package lz4block

// These name what UncompressBlock, the two CompressBlocks and the two CompressBlockWithDicts promise and ask for, so they have to be
// trusted. Only go2lean, which reads the package with the tag lean, sees this file and proof_lean.go, which has what the proofs alone need.

// space is how many bytes of memory a program has at most, for slices that do not overlap.
const space = 1<<48 - 32

// stands is that dst[:n] is what src stands for by the format. An empty src is an empty block.
//
//lean:def if src0.data.size = 0 then n = 0 else ∃ out, Lz4.Block.decode (Bridge.bytes dict0) dst0.data.size (Bridge.bytes src0) = some out ∧ n.toInt = out.length ∧ out.length ≤ dst0.data.size ∧ (Bridge.bytes dst).take out.length = out
func stands(src0, dst0, dict0, dst []byte, n int) bool { return true }

// invalid is that src stands for nothing that fits in dst.
//
//lean:def src0.data.size ≠ 0 ∧ Lz4.Block.decode (Bridge.bytes dict0) dst0.data.size (Bridge.bytes src0) = none
func invalid(src0, dst0, dict0 []byte) bool { return true }

// same is that src is unchanged.
//
//lean:def src = src0
func same(src, src0 []byte) bool { return true }

// short is len(dst) < CompressBlockBound(len(src)).
//
//lean:def dst.data.size < Lz4.Enc.bound src.data.size
func short(dst, src []byte) bool { return true }

// block is that dst[:n] is a block that stands for src: Valid of proofs/Lz4/TCB/Encode.lean.
//
//lean:def Lz4.Enc.Valid [] (Bridge.bytes src) ((Bridge.bytes dst).take n.toInt.toNat) ∧ n.toInt ≤ dst.data.size
func block(dst, src []byte, n int) bool { return true }

// ready is that the arrays in c have the lengths of their types.
//
//lean:def c ≠ none ∧ (c.getD default).table.data.size = 65536 ∧ (c.getD default).inUse.data.size = 2048
func ready(c *Compressor) bool { return true }

// keepsDict is that the dictionary in c is as it was, and keepsDictHC is that too.
//
//lean:def (c.getD default).dict = (c0.getD default).dict ∧ (c.getD default).dictData = (c0.getD default).dictData
func keepsDict(c, c0 *Compressor) bool { return true }

//lean:def (c.getD default).dict = (c0.getD default).dict
func keepsDictHC(c, c0 *CompressorHC) bool { return true }

// readyHC is that the tables in c have the lengths of their types and no dictionary, and only zeros in hashTable if not dirty.
//
//lean:def c ≠ none ∧ HcGo.Ready (c.getD default).small.hashTable (c.getD default).small.chainTable (c.getD default).small.start.toInt (c.getD default).smallDirty ∧ ∀ t, (c.getD default).large = some t → HcGo.Ready t.hashTable t.chainTable 0 (c.getD default).largeDirty
func readyHC(c *CompressorHC) bool { return true }

// blockWith is that dst[:n] is a block that stands for src, given dict.
//
//lean:def Lz4.Enc.Valid (Bridge.bytes dict) (Bridge.bytes src) ((Bridge.bytes dst).take n.toInt.toNat) ∧ n.toInt ≤ dst.data.size
func blockWith(dst, src, dict []byte, n int) bool { return true }

// readyDict is that c has no dictionary, or one and its index: Indexed of proofs/Lz4/TCB/Go.lean. readyDictHC is that too, with IndexedHC.
//
//lean:def (c.getD default).dict.data.size ≤ 65536 ∧ ((c.getD default).dictData = none → (c.getD default).dict.data.size = 0) ∧ ∀ d, (c.getD default).dictData = some d → DictGo.Indexed d.table d.inUse (c.getD default).dict.data.size
func readyDict(c *Compressor) bool { return true }

//lean:def ∀ d, (c.getD default).dict = some d → d.dict.data.size ≤ 65536 ∧ DictGo.IndexedHC d.tables.hashTable d.tables.chainTable d.dict.data.size
func readyDictHC(c *CompressorHC) bool { return true }

// readyBoth is that c is what its two compressors ask for. It has no hc until a level needs that.
//
//lean:def c ≠ none ∧ ready (some (c.getD default).fast) ∧ readyDict (some (c.getD default).fast) ∧ ∀ h, (c.getD default).hc = some h → readyHC (some h) ∧ readyDictHC (some h)
func readyBoth(c *DictCompressor) bool { return true }
