//go:build lean

//lean:import Lz4.Go.Bridge
//lean:import Lz4.Go.HCBridge

package lz4block

// These name what the contracts of other functions and the invariants of loops say. Lean checks that they are enough, so nobody has to
// trust them.

// decoded is what the assembly promises: Block.Decoded of proofs/Lz4/Contract/Go.lean.
//
//lean:def Lz4.Block.Decoded (Bridge.bytes dst0) (Bridge.bytes src0) (Bridge.bytes dict0) (Bridge.bytes dst) (Bridge.bytes src) (Bridge.bytes dict) n.toInt
func decoded(dst0, src0, dict0, dst, src, dict []byte, n int) bool { return true }

// holds is what the assembly asks for and keeps: Enc.Vars.Ok of proofs/Lz4/Contract/Go.lean.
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

// sized is that the arrays have the lengths of their types.
//
//lean:def table ≠ none ∧ (table.getD default).data.size = 65536 ∧ ∀ u, inUse = some u → u.data.size = 2048
func sized(table *[htSize]uint16, inUse *[htSize / 32]uint32) bool { return true }

// unset is that no entry of table is in use.
//
//lean:def ∃ u, inUse = some u ∧ ∀ i : Nat, u.data[i]! = 0
func unset(inUse *[htSize / 32]uint32) bool { return true }

// In what follows, src[:dl] is the dictionary, if there is one, and the rest of src is what is compressed.

// valid is that dst[:di] is sequences up to anchor.
//
//lean:def Lz4.Enc.Seqs (Bridge.bytes src) dl.toInt.toNat ((Bridge.bytes dst).take di.toInt.toNat) anchor.toInt.toNat ∧ di.toInt ≤ dst.data.size ∧ 0 ≤ anchor.toInt ∧ anchor.toInt ≤ src.data.size
func valid(dst, src []byte, dl, di, anchor int) bool { return true }

// shortFor is len(dst) < CompressBlockBound(len(src) - dl).
//
//lean:def dst.data.size < Lz4.Enc.bound (src.data.size - dl.toInt.toNat)
func shortFor(dst, src []byte, dl int) bool { return true }

// blockFor is that dst[:n] is a block that stands for src[dl:], given the dictionary.
//
//lean:def Lz4.Enc.Valid ((Bridge.bytes src).take dl.toInt.toNat) ((Bridge.bytes src).drop dl.toInt.toNat) ((Bridge.bytes dst).take n.toInt.toNat) ∧ n.toInt ≤ dst.data.size
func blockFor(dst, src []byte, dl, n int) bool { return true }

// bounded is that r is CompressBlockBound(n).
//
//lean:def r.toInt = Lz4.Enc.bound n.toInt.toNat
func bounded(n, r int) bool { return true }

// run is that dst[:di] is sequences up to anchor, and the start of the last one, with left still to add to the length of its literals.
//
//lean:def Bridge.Run (Bridge.bytes dst) (Bridge.bytes src) dl.toInt.toNat di.toInt anchor.toInt left.toInt
func run(dst, src []byte, dl, di, anchor, left int) bool { return true }

// cleared is that no entry of c.table is in use.
//
//lean:def ∀ i : Nat, (c.getD default).inUse.data[i]! = 0
func cleared(c *Compressor) bool { return true }

// rest is what is left for compressBlockCore to do, which is nothing once dst is too short.
//
//lean:def if di.toInt < 0 then 0 else sn.toInt - si.toInt + 1
func rest(sn, si, di int) int { return 0 }

// sound is that t has positions of src before from, each in the entry for its hash: Tabs.Ok and Tabs.Hashed of
// proofs/Lz4/Contract/HC.lean. The dictionary is src[:t.start].
//
//lean:def t ≠ none ∧ (0 ≤ (t.getD default).start.toInt ∧ (t.getD default).start.toInt ≤ src.data.size) ∧ HcGo.Sound (Bridge.bytes src) (t.getD default).hashTable (t.getD default).chainTable (t.getD default).start.toInt start.toInt
func sound[T hcPosition](t *hcTables[T], src []byte, start int) bool { return true }

// keepsStart is that t.start is as it was.
//
//lean:def (t.getD default).start = (t0.getD default).start
func keepsStart[T hcPosition](t, t0 *hcTables[T]) bool { return true }

// asks is what the assembly asks for, with table entries of w bytes: Hc.Vars.Ok of proofs/Lz4/Contract/Go.lean.
//
//lean:def HcGo.Arrays hash chain ∧ (HcGo.vars src hash chain (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt))).Ok w.toInt.toNat start.toInt si.toInt low.toInt sn.toInt longest.toInt depth.toInt room.toInt
func asks[T hcPosition](w int, src []byte, hash, chain *[htSize]T, seqs []hcSeq, start, si, low, sn, longest, depth, room int) bool {
	return true
}

// gives is what a call promises: Hc.Vars.Next.
//
//lean:def HcGo.Arrays hash chain ∧ (HcGo.vars src0 hash0 chain0 (seqs0.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt))).Next (HcGo.vars src hash chain (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt))) si.toInt low.toInt sn.toInt longest.toInt size.toInt searched.toInt
func gives[T hcPosition](src0 []byte, hash0, chain0 *[htSize]T, seqs0 []hcSeq, src []byte, hash, chain *[htSize]T, seqs []hcSeq, si, low, sn, longest, size, searched int) bool {
	return true
}

// wide is that a T can hold each position in src.
//
//lean:def HcGo.Fits T src.data.size
func wide[T hcPosition](t *hcTables[T], src []byte) bool { return true }

// finds is that seqs[:n] are matches in order, longer than longest, none of which starts before low or after next-1. If they fill
// seqs, the last has at least 4 bytes from there on.
//
//lean:def HcGo.Finds (Bridge.bytes src) ((seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).take n.toInt.toNat) seqs.data.size low.toInt longest.toInt next.toInt
func finds(src []byte, seqs []hcSeq, n, low, longest, next int) bool { return true }

// found is finds for the only match, m.
//
//lean:def HcGo.One (Bridge.bytes src) (m.pos.toInt, m.mLen.toInt, m.offset.toInt) low.toInt longest.toInt next.toInt
func found(src []byte, m hcSeq, low, longest, next int) bool { return true }

// atSearch2 is what holds at search2, and atSearch3 at search3.
//
//lean:def HcGo.At2 (Bridge.bytes src) (m0.pos.toInt, m0.mLen.toInt, m0.offset.toInt) (m1.pos.toInt, m1.mLen.toInt, m1.offset.toInt) start.toInt anchor.toInt
func atSearch2(src []byte, m0, m1 hcSeq, start, anchor int) bool { return true }

//lean:def HcGo.At3 (Bridge.bytes src) (m1.pos.toInt, m1.mLen.toInt, m1.offset.toInt) (m2.pos.toInt, m2.mLen.toInt, m2.offset.toInt) start.toInt anchor.toInt
func atSearch3(src []byte, m1, m2 hcSeq, start, anchor int) bool { return true }

// isAfter is that r is m.after(m1), and isUntil that it is m.until(pos), on numbers that do not overflow.
//
//lean:def HcGo.After (m.pos.toInt, m.mLen.toInt, m.offset.toInt) (m1.pos.toInt, m1.mLen.toInt, m1.offset.toInt) (r.pos.toInt, r.mLen.toInt, r.offset.toInt)
func isAfter(m, m1, r hcSeq) bool { return true }

//lean:def (r.pos.toInt, r.mLen.toInt, r.offset.toInt) = (m.pos.toInt, min m.mLen.toInt (pos.toInt - m.pos.toInt), m.offset.toInt)
func isUntil(m hcSeq, pos int32, r hcSeq) bool { return true }

// In what follows, dst0[:di0] is what encodeHC was to add to, and first where it was to start.

// todo is that it has added sequences up to anchor, where seqs[:i] end if they started from first, and seqs[i:] are matches in order
// from there on.
//
//lean:def HcGo.Todo (Bridge.bytes dst) ((Bridge.bytes dst0).take di0.toInt.toNat) (Bridge.bytes src) first.toInt.toNat (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)) di.toInt anchor.toInt i.toInt ∧ anchor.toInt = HcGo.End ((seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).take i.toInt.toNat) first.toInt
func todo(dst0 []byte, di0 int, dst, src []byte, seqs []hcSeq, di, anchor, i, first int) bool {
	return true
}

// added is that it has added sequences up to anchor.
//
//lean:def HcGo.Done (Bridge.bytes dst) ((Bridge.bytes dst0).take di0.toInt.toNat) (Bridge.bytes src) first.toInt.toNat di.toInt anchor.toInt
func added(dst0 []byte, di0, first int, dst, src []byte, di, anchor int) bool { return true }

// tight is that dst has so little room after dst[:di] that what precedes it, and a block for src[anchor:], need not fit.
//
//lean:def HcGo.Tight (Bridge.bytes dst) (Bridge.bytes src) di.toInt.toNat anchor.toInt.toNat
func tight(dst, src []byte, di, anchor int) bool { return true }

// ends is that seqs end at last, or first if there are none.
//
//lean:def last.toInt = HcGo.End (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)) first.toInt
func ends(seqs []hcSeq, first, last int) bool { return true }

// written is that dst[:di] is sequences up to anchor.
//
//lean:def 0 ≤ di.toInt ∧ valid dst src dl di anchor
func written(dst, src []byte, dl, di, anchor int) bool { return true }

// litRun is that encodeHC has added sequences up to anchor, a token, and the start of the length of its literals, with l still to add.
//
//lean:def HcGo.LitRun (Bridge.bytes dst) ((Bridge.bytes dst0).take di0.toInt.toNat) (Bridge.bytes src) first.toInt.toNat di.toInt anchor.toInt lLen.toInt mLen.toInt l.toInt
func litRun(dst0 []byte, di0, first int, dst, src []byte, di, anchor, lLen, mLen, l int) bool {
	return true
}

// matchRun is that encodeHC has added sequences and all of the one for s but the end of its match length, with l still to add.
//
//lean:def HcGo.MatchRun (Bridge.bytes dst) ((Bridge.bytes dst0).take di0.toInt.toNat) (Bridge.bytes src) first.toInt.toNat (s.pos.toInt, s.mLen.toInt, s.offset.toInt) di.toInt l.toInt
func matchRun(dst0 []byte, di0, first int, dst, src []byte, s hcSeq, di, l int) bool { return true }

// usable is that t can be used again once its hashTable is zeroed.
//
//lean:def t ≠ none ∧ HcGo.Ready (t.getD default).hashTable (t.getD default).chainTable (t.getD default).start.toInt true
func usable[T hcPosition](t *hcTables[T]) bool { return true }

// whole is that the arrays in t have the lengths of their types.
//
//lean:def t ≠ none ∧ (t.getD default).hashTable.data.size = 65536 ∧ (t.getD default).chainTable.data.size = 65536
func whole[T hcPosition](t *hcTables[T]) bool { return true }

// swept is that unset would leave only zeros in the hashTable of t, if there is no dictionary: placed from 0 on.
//
//lean:def (t.getD default).start.toInt = 0 → HcGo.Placed (Bridge.bytes src) (t.getD default).hashTable 0
func swept[T hcPosition](t *hcTables[T], src []byte) bool { return true }

// placed is that each entry in the hashTable of t is 0, or the position of 4 bytes of src from i on, and is where their hash puts it.
//
//lean:def HcGo.Placed (Bridge.bytes src) (t.getD default).hashTable i.toInt
func placed[T hcPosition](t *hcTables[T], src []byte, i int) bool { return true }

// hashes is that h is the hash of the 4 bytes in x.
//
//lean:def h.toNat = x.toNat * 2654435761 % 4294967296 / 65536
func hashes(x, h uint32) bool { return true }

// empty is that t is usable, and has only zeros in hashTable.
//
//lean:def t ≠ none ∧ HcGo.Ready (t.getD default).hashTable (t.getD default).chainTable (t.getD default).start.toInt false
func empty[T hcPosition](t *hcTables[T]) bool { return true }
