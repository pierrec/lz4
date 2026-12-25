//go:build lean

//lean:import Lz4.Go.Bridge

package lz4block

// These name what the contracts in this package's comments say. Only go2lean, which reads the package with the tag lean, sees this file.

// decoded is what the assembly promises: Block.Decoded of proofs/Lz4/Spec/Go.lean.
//
//lean:def Lz4.Block.Decoded (Bridge.bytes dst0) (Bridge.bytes src0) (Bridge.bytes dict0) (Bridge.bytes dst) (Bridge.bytes src) (Bridge.bytes dict) n.toInt
func decoded(dst0, src0, dict0, dst, src, dict []byte, n int) bool { return true }

// stands is that dst[:n] is what src stands for by the format. An empty src is an empty block.
//
//lean:def if src0.data.size = 0 then n = 0 else ∃ out, Lz4.Block.decode (Bridge.bytes dict0) dst0.data.size (Bridge.bytes src0) = some out ∧ n.toInt = out.length ∧ out.length ≤ dst0.data.size ∧ (Bridge.bytes dst).take out.length = out
func stands(src0, dst0, dict0, dst []byte, n int) bool { return true }

// invalid is that src stands for nothing that fits in dst.
//
//lean:def src0.data.size ≠ 0 ∧ Lz4.Block.decode (Bridge.bytes dict0) dst0.data.size (Bridge.bytes src0) = none
func invalid(src0, dst0, dict0 []byte) bool { return true }

// holds is what the assembly asks for and keeps: Enc.Vars.Ok of proofs/Lz4/Spec/Go.lean.
//
//lean:def table ≠ none ∧ (Bridge.vars dst src table inUse).Ok si.toInt di.toInt anchor.toInt
func holds(dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, si, di, anchor int) bool {
	return true
}

// chunked is what a call promises: Enc.Vars.Chunk.
//
//lean:def table ≠ none ∧ (Bridge.vars dst0 src0 table0 inUse0).Chunk (Bridge.vars dst src table inUse) stop.toInt si.toInt di.toInt anchor.toInt
func chunked(dst0, src0 []byte, table0 *[htSize]uint16, inUse0 *[htSize / 32]uint32, dst, src []byte, table *[htSize]uint16, inUse *[htSize / 32]uint32, stop, si, di, anchor int) bool {
	return true
}

// same is that src is unchanged.
//
//lean:def src = src0
func same(src, src0 []byte) bool { return true }

// sized is that the arrays have the lengths of their types.
//
//lean:def table ≠ none ∧ (table.getD default).data.size = 65536 ∧ ∀ u, inUse = some u → u.data.size = 2048
func sized(table *[htSize]uint16, inUse *[htSize / 32]uint32) bool { return true }

// unset is that no entry of table is in use.
//
//lean:def ∃ u, inUse = some u ∧ ∀ i : Nat, u.data.getD i 0 = 0
func unset(inUse *[htSize / 32]uint32) bool { return true }

// valid is that dst[:di] is sequences up to anchor.
//
//lean:def Lz4.Enc.Seqs (Bridge.bytes src) ((Bridge.bytes dst).take di.toInt.toNat) anchor.toInt.toNat ∧ di.toInt ≤ dst.data.size ∧ 0 ≤ anchor.toInt
func valid(dst, src []byte, di, anchor int) bool { return true }

// short is len(dst) < CompressBlockBound(len(src)).
//
//lean:def dst.data.size < Lz4.Enc.bound src.data.size
func short(dst, src []byte) bool { return true }

// bounded is that r is CompressBlockBound(n).
//
//lean:def r.toInt = Lz4.Enc.bound n.toInt.toNat
func bounded(n, r int) bool { return true }

// block is that dst[:n] is a block that stands for src: Good of proofs/Lz4/Spec/Encode.lean.
//
//lean:def Lz4.Enc.Valid (Bridge.bytes src) ((Bridge.bytes dst).take n.toInt.toNat) ∧ n.toInt ≤ dst.data.size
func block(dst, src []byte, n int) bool { return true }

// run is that dst[:di] is sequences up to anchor, and the start of the last one, with left still to add to the length of its literals.
//
//lean:def Bridge.Run (Bridge.bytes dst) (Bridge.bytes src) di.toInt anchor.toInt left.toInt
func run(dst, src []byte, di, anchor, left int) bool { return true }

// ready is that the arrays in c have the lengths of their types.
//
//lean:def c ≠ none ∧ (c.getD default).table.data.size = 65536 ∧ (c.getD default).inUse.data.size = 2048
func ready(c *Compressor) bool { return true }

// cleared is that no entry of c.table is in use.
//
//lean:def ∀ i : Nat, (c.getD default).inUse.data.getD i 0 = 0
func cleared(c *Compressor) bool { return true }

// rest is what is left for compressChunks to do, which is nothing once dst is too short.
//
//lean:def if di.toInt < 0 then 0 else sn.toInt - si.toInt + 1
func rest(sn, si, di int) int { return 0 }
