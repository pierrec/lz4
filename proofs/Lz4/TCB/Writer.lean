import Lz4.TCB.Frame
import Lz4.TCB.Go
import internal.lz4stream.lz4stream_gen
/-! **Trusted**: what the code around the block compressors and `header` does with them: `Writer`, `CompressingReader`, their options, and `Frame`
and `FrameDataBlock`, which do the I/O. This is about a frame that they have written all of, up to a `Close` with no error, with options given
only to `Apply`, which rejects them once a frame has begun. It says that they write the blocks in the order of the input, with goroutines or
without, that nothing changes the data of a block before it is written, and that `f.checksum` is the hash of all blocks. It leaves out the
levels that reproduce the C library's output, `CCompatFast` and `CCompatLevel2` to `CCompatLevel12`, whose compressors have no proof. -/
open Go2Lean (Slice Err World)
open Lz4.Block (Byte)
open Fmt (le)
namespace internal.lz4stream
open internal.lz4block (Compressor CompressorHC DictCompressor ready readyHC readyBoth)

/-- `initW` makes `fd` into `fd'`. -/
def Inits (fd fd' : FrameDescriptor) : Prop := FrameDescriptor.initW (some fd) = .ok (some fd')
/-- What a descriptor can be after options, and after other frames of the same `Writer`. `BlockSizeOption`, `SizeOption` and `DictionaryIDOption`
each call the method here, and the two for checksums their setter. Those are the Go code, with any arguments. That the options do nothing else to
a descriptor is said here by hand. `check.py` fails if other code uses one in a way that it does not list. -/
inductive Configured : FrameDescriptor → Prop
  | new : Configured {}
  /-- `BlockSizeOption` returns the error, if there is one, and then the descriptor is as it was. -/
  | blockSize {fd fd' size legacy} : Configured fd → FrameDescriptor.SetBlockSize (some fd) size legacy = .ok (none, some fd') → Configured fd'
  | size {fd fd' n} : Configured fd → FrameDescriptor.SetSize (some fd) n = .ok (some fd') → Configured fd'
  | dictID {fd fd' id} : Configured fd → FrameDescriptor.SetDictID (some fd) id = .ok (some fd') → Configured fd'
  | blockSums {fd v r f} : Configured fd → DescriptorFlags.BlockChecksumSet (some fd.Flags) v = .ok (r, some f) → Configured { fd with Flags := f }
  | contentSum {fd v r f} : Configured fd → DescriptorFlags.ContentChecksumSet (some fd.Flags) v = .ok (r, some f) → Configured { fd with Flags := f }
  | init {fd fd'} : Configured fd → Inits fd fd' → Configured fd'
  /-- `header` and `Reset` change nothing else. -/
  | checksum {fd c} : Configured fd → Configured { fd with Checksum := c }

/-- Compressing `src` into `dst` returns `n` and makes `dst` into `dst'`. Each compressor is a new one, or as an earlier call left it, also if it
comes from a pool. -/
inductive Compresses (dict src dst : Slice UInt8) (n : Int64) (dst' : Slice UInt8) : Prop
  | fast {c err c' src' w w'} : dict.data.size = 0 → ready c → Compressor.CompressBlock c src dst w = .ok ((n, err, c', src', dst'), w') →
      Compresses dict src dst n dst'
  | hc {c level err c' w w'} : dict.data.size = 0 → readyHC c → CompressorHC.CompressBlock c src dst level w = .ok ((n, err, c', dst'), w') →
      Compresses dict src dst n dst'
  | dict {c level err c' src' w w'} : readyBoth c → DictCompressor.CompressBlock c src dst dict level w = .ok ((n, err, c', src', dst'), w') →
      Compresses dict src dst n dst'

/-- `FrameDataBlock` writes `enc` for the block `src`. It compresses into a buffer as long as `src`, so that data which does not get shorter is
stored as it is, but a legacy frame gets one that is always long enough. `word` was the size of an earlier block. -/
def WritesBlock (legacy : Bool) (fd : FrameDescriptor) (dict src : Slice UInt8) (enc : List Byte) : Prop :=
  ∃ (dst dst' : Slice UInt8) (n : Int64) (word word' word'' : UInt32) (r r' : Option DataBlockSize) (data : List Byte) (sum : Bool),
    dst.data.size = (if legacy then Lz4.Enc.bound src.data.size else src.data.size) ∧ Compresses dict src dst n dst' ∧
    data = (if n = 0 then Bridge.bytes src else (Bridge.bytes dst').take n.toInt.toNat) ∧
    DataBlockSize.UncompressedSet (some word) (decide (n = 0)) = .ok (r, some word') ∧
    DataBlockSize.sizeSet' (some word') (.ofNat data.length) = .ok (r', some word'') ∧
    DescriptorFlags.BlockChecksum fd.Flags = .ok sum ∧
    enc = le 4 word''.toNat ++ (data ++ (if !legacy && sum then le 4 (Fmt.xxh32 data) else []))
/-- It writes `enc` for all of `src`, in blocks of at most `most` bytes. -/
inductive WritesBlocks (legacy : Bool) (fd : FrameDescriptor) (dict : Slice UInt8) (most : Int64) : List Byte → List Byte → Prop
  | nil : WritesBlocks legacy fd dict most [] []
  | cons {src : Slice UInt8} {enc rest encs} : src.len ≤ most → WritesBlock legacy fd dict src enc → WritesBlocks legacy fd dict most rest encs →
      WritesBlocks legacy fd dict most (Bridge.bytes src ++ rest) (enc ++ encs)

/-- For the input `src`, `Writer` writes `file`. The options reject a dictionary for a legacy frame, which has blocks of
`Block8Mb`. For others, `Writer` rejects a block size that the format does not have, and `Close` a size of the input that is not the one in
the header. -/
def Writes (legacy : Bool) (dict : Slice UInt8) (src file : List Byte) : Prop :=
  ∃ (fd fd' : FrameDescriptor) (b b' : Slice UInt8) (n : Int64) (w w' : World) (i : internal.lz4block.BlockSizeIndex) (most : Int64) (enc : List Byte)
    (size sum : Bool), (if legacy then Configured fd ∧ dict.data.size = 0 ∧ internal.lz4block.Index 8388608 = .ok i else
      (∃ fd0, Configured fd0 ∧ Inits fd0 fd) ∧ DescriptorFlags.BlockSizeIndex fd.Flags = .ok i ∧ internal.lz4block.BlockSizeIndex.IsValid i = .ok true) ∧
    internal.lz4block.BlockSizeIndex.Size i = .ok most ∧
    b.data.size = 19 ∧ FrameDescriptor.header (some fd) b legacy w = .ok ((n, some fd', b'), w') ∧
    WritesBlocks legacy fd' dict most src enc ∧
    DescriptorFlags.Size fd'.Flags = .ok size ∧ (!legacy && size → UInt64.ofNat src.length = fd'.ContentSize) ∧
    DescriptorFlags.ContentChecksum fd'.Flags = .ok sum ∧
    file = (Bridge.bytes b').take n.toInt.toNat ++ (enc ++ (if legacy then [] else le 4 0 ++ (if sum then le 4 (Fmt.xxh32 src) else [])))
end internal.lz4stream
