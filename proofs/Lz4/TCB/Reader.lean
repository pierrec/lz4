import Lz4.TCB.Frame
import Lz4.TCB.Go
import internal.lz4stream.lz4stream_gen
/-! **Trusted**: what the code around `parser` in `internal/lz4stream` does with it: `Frame`, `FrameDataBlock` and `Reader`, which do the I/O.
They read the piece that `next` names, pass it to the method for it, and stop at the first error. A `Reader` also rejects a frame with a
dictionary ID if it has no dictionary, or one with another ID. This leaves that out, so it is about a `Reader` that accepts the IDs in the file. -/
open Go2Lean (Slice GoM Err)
open Lz4.Block (Byte)
open Fmt (le)
namespace internal.lz4stream
/-- `m` returns `q` and no error. -/
def Goes (m : GoM (Option Err × Option parser)) (q : parser) : Prop := m = .ok (none, some q)
/-- The flags of a descriptor. -/
def linked (p : parser) : Bool := p.Descriptor.flags.toNat / 32 % 2 == 0
def blockSums (p : parser) : Bool := p.Descriptor.flags.toNat / 16 % 2 == 1
def contentSum (p : parser) : Bool := p.Descriptor.flags.toNat / 4 % 2 == 1
/-- How long a block may be when it is decoded. -/
def room (p : parser) : Nat := if p.legacy then Fmt.legacyMax else 2 ^ (2 * (p.Descriptor.flags.toNat / 4096 % 8) + 8)
/-- The data of a block, which stands for `new` if `seen` is the output of the frame before it. `Block.decode` is what `UncompressBlock` is proved
to do, but for no data at all, which it takes for no output. -/
def Stands (dict seen : List Byte) (p : parser) (data new : List Byte) : Prop :=
  if p.word.toNat < 2 ^ 31 ∧ data ≠ [] then
    Lz4.Block.decode (if p.legacy then [] else if linked p then dict ++ seen else dict) (room p) data = some new
  else new = data ∧ new.length ≤ room p

/-- From `p`, with `seen` the output of the frame so far, `Reader` reads all of `file` with no error, and returns `out`. -/
inductive Reads (dict : List Byte) : parser → List Byte → List Byte → List Byte → Prop
  | stop {p seen} : parser.mayEnd (some p) = .ok true → p.next ≠ 4 → Reads dict p seen [] []
  | magic {p q seen x file out} : p.next = 0 → Goes (parser.magic (some p) x) q → Reads dict q [] file out →
      Reads dict p seen (le 4 x.toNat ++ file) out
  | skip {p q seen data file out} : p.next = 1 → data.length < 2 ^ 32 → parser.skipped (some p) = .ok (some q) → Reads dict q [] file out →
      Reads dict p seen (le 4 data.length ++ (data ++ file)) out
  | descriptor {p q seen} {b : Slice UInt8} {f : UInt16} {n w w' file out} : p.next = 2 → (Bridge.bytes b).take 2 = le 2 f.toNat →
      DescriptorFlags.descriptorLen' f = .ok n → (b.data.size : Int) = n.toInt → parser.descriptor (some p) b w = .ok ((none, some q), w') →
      Reads dict q [] file out → Reads dict p seen (Bridge.bytes b ++ file) out
  | block {p q seen x file out} : p.next = 3 → Goes (parser.block (some p) x) q → Reads dict q seen file out →
      Reads dict p seen (le 4 x.toNat ++ file) out
  | image {p q seen out} : p.next = 4 → Goes (parser.peek (some p) false) q → Reads dict q [] [] out → Reads dict p seen [] out
  | peek {p q seen file out} : p.next = 4 → file ≠ [] → Goes (parser.peek (some p) true) q → Reads dict q seen file out → Reads dict p seen file out
  | data {p q seen data new file out} : p.next = 5 → (data.length : Int) = p.length.toInt → Stands dict seen p data new →
      parser.dataRead (some p) = .ok (some q) → Reads dict { q with size := q.size + .ofNat new.length } (seen ++ new) file out →
      Reads dict p seen (data ++ ((if blockSums p then le 4 (Fmt.xxh32 data) else []) ++ file)) (new ++ out)
  | «end» {p q seen} {want got : UInt32} {file out} : p.next = 6 → (if contentSum p then got.toNat = Fmt.xxh32 seen else want = 0 ∧ got = 0) →
      Goes (parser.end (some p) want got) q → Reads dict q [] file out →
      Reads dict p seen ((if contentSum p then le 4 want.toNat else []) ++ file) out
end internal.lz4stream
