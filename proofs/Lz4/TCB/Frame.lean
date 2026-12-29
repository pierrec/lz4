import Lz4.TCB.Encode
/-! # What an `.lz4` file can be read as

**Trusted**: written from lz4's `doc/lz4_Frame_format.md`, version 1.6.4, and not from the Go code. `File dict file out` is that `file` can be
read as `out`, if `dict` is the dictionary to use. `Lz4/Frame.lean` proves that no file can be read in two ways with the same dictionary.

A decoder gets `dict` from its caller. A frame can have an ID for it, but the format does not say which dictionary that is.

CHOICE marks where this accepts more than the format does, because decoders do. What is proved of every `File` holds without that too. -/
namespace Fmt
open Lz4.Block (Byte)

/-- `n` in `k` bytes, the lowest first. -/
def le : Nat → Nat → List Byte
  | 0, _ => []
  | k + 1, n => b n :: le k (n / 256)

/-! ### xxHash-32, with a seed of 0, from `doc/xxhash_spec.md` -/
namespace XXH32
def p1 : BitVec 32 := 0x9E3779B1
def p2 : BitVec 32 := 0x85EBCA77
def p3 : BitVec 32 := 0xC2B2AE3D
def p4 : BitVec 32 := 0x27D4EB2F
def p5 : BitVec 32 := 0x165667B1

/-- The number that bytes are, the lowest first. -/
def word (s : List Byte) : BitVec 32 := s.foldr (fun x n => n <<< 8 ||| x.setWidth 32) 0
def round (acc lane : BitVec 32) : BitVec 32 := (acc + lane * p2).rotateLeft 13 * p1

structure Lanes where (v1 v2 v3 v4 : BitVec 32)
def start : Lanes := ⟨p1 + p2, p2, 0, 0 - p1⟩
/-- All stripes of 16 bytes, with what is left after them. `fuel` is at least their number. -/
def stripes : Nat → Lanes → List Byte → Lanes × List Byte
  | fuel + 1, v, a0 :: a1 :: a2 :: a3 :: b0 :: b1 :: b2 :: b3 :: c0 :: c1 :: c2 :: c3 :: d0 :: d1 :: d2 :: d3 :: s =>
    stripes fuel ⟨round v.v1 (word [a0, a1, a2, a3]), round v.v2 (word [b0, b1, b2, b3]), round v.v3 (word [c0, c1, c2, c3]), round v.v4 (word [d0, d1, d2, d3])⟩ s
  | _, v, s => (v, s)
def merge (v : Lanes) : BitVec 32 := v.v1.rotateLeft 1 + v.v2.rotateLeft 7 + v.v3.rotateLeft 12 + v.v4.rotateLeft 18

/-- The last 15 bytes or fewer. -/
def tail (acc : BitVec 32) : List Byte → BitVec 32
  | a :: b :: c :: d :: s => tail ((acc + word [a, b, c, d] * p3).rotateLeft 17 * p4) s
  | a :: s => tail ((acc + word [a] * p5).rotateLeft 11 * p1) s
  | [] => acc

def avalanche (h : BitVec 32) : BitVec 32 :=
  let h := (h ^^^ h >>> 15) * p2
  let h := (h ^^^ h >>> 13) * p3
  h ^^^ h >>> 16
end XXH32
open XXH32 in
def xxh32 (s : List Byte) : Nat :=
  let (acc, rest) := if s.length < 16 then (p5, s) else let (v, rest) := stripes s.length start s; (merge v, rest)
  (avalanche (tail (acc + BitVec.ofNat 32 s.length) rest)).toNat

/-! ### A frame -/
/-- A frame descriptor, but for its version, which is 1, its reserved bits, which are 0, and its checksum. -/
structure Desc where
  /-- Block Independence is 0. -/
  linked : Bool
  blockSums : Bool
  contentSum : Bool
  size : Option Nat
  dictID : Option Nat
  /-- The code for Block Maximum Size. -/
  maxCode : Nat
namespace Desc
def Ok (d : Desc) : Prop := (∀ n ∈ d.size, n < 2 ^ 64) ∧ (∀ n ∈ d.dictID, n < 2 ^ 32) ∧ 4 ≤ d.maxCode ∧ d.maxCode ≤ 7
/-- 64 KB, 256 KB, 1 MB or 4 MB. -/
def max (d : Desc) : Nat := 2 ^ (2 * d.maxCode + 8)
/-- The FLG byte. -/
def flg (d : Desc) : Nat :=
  64 + 32 * (!d.linked).toNat + 16 * d.blockSums.toNat + 8 * d.size.isSome.toNat + 4 * d.contentSum.toNat + d.dictID.isSome.toNat
def fields (d : Desc) : List Byte := b d.flg :: b (16 * d.maxCode) :: ((d.size.elim [] (le 8)) ++ (d.dictID.elim [] (le 4)))
/-- The magic number, the descriptor, and the second byte of its checksum. -/
def header (d : Desc) : List Byte := le 4 0x184D2204 ++ (d.fields ++ [b (xxh32 d.fields / 256)])
/-- What follows the data of a block, which is the checksum of the data as it is in the frame. -/
def blockSum (d : Desc) (data : List Byte) : List Byte := if d.blockSums then le 4 (xxh32 data) else []
/-- What follows the end mark. -/
def outSum (d : Desc) (out : List Byte) : List Byte := if d.contentSum then le 4 (xxh32 out) else []
/-- What matches in a block can refer to, if `out` is the output before it. `Fmt.Block` keeps them to the last 64 KB of it. -/
def window (d : Desc) (dict out : List Byte) : List Byte := if d.linked then dict ++ out else dict
end Desc

/-- The bytes `enc` are blocks that take the output from `out` to `fin`. Neither the data of a block nor what it decodes to is longer than
the maximum. An uncompressed block may be empty: its size then is not 0, which is the end mark. -/
inductive Blocks (d : Desc) (dict : List Byte) : List Byte → List Byte → List Byte → Prop
  | nil (out) : Blocks d dict out [] out
  | compressed {out data new enc fin} : Block (d.window dict out) data new → data.length ≤ d.max → new.length ≤ d.max →
      Blocks d dict (out ++ new) enc fin → Blocks d dict out (le 4 data.length ++ (data ++ (d.blockSum data ++ enc))) fin
  | uncompressed {out data enc fin} : data.length ≤ d.max →
      Blocks d dict (out ++ data) enc fin → Blocks d dict out (le 4 (2 ^ 31 + data.length) ++ (data ++ (d.blockSum data ++ enc))) fin

/-- `frame` can be read as `out`.
CHOICE: a content size of 0 may also stand for one that is not known, as in lz4's own library. -/
def Frame (dict frame out : List Byte) : Prop :=
  ∃ (d : Desc) (enc : List Byte), d.Ok ∧ Blocks d dict [] enc out ∧ (∀ n ∈ d.size, n = out.length ∨ n = 0) ∧
    frame = d.header ++ (enc ++ (le 4 0 ++ d.outSum out))

/-! ### A legacy frame -/
def legacyMax : Nat := 2 ^ 23
/-- The bytes `enc` are blocks of a legacy frame that stand for `out`. They are independent, and no longer than a compressor can make them,
which is less than any magic number. So a decoder can tell the next frame from another block.
CHOICE: the format says that all but the last decode to 8 MB. Here each may be shorter. -/
inductive LegacyBlocks : List Byte → List Byte → Prop
  | nil : LegacyBlocks [] []
  | compressed {data new enc out} : Block [] data new → data.length ≤ Lz4.Enc.bound legacyMax → new.length ≤ legacyMax →
      LegacyBlocks enc out → LegacyBlocks (le 4 data.length ++ (data ++ enc)) (new ++ out)
  /-- CHOICE: the format has no uncompressed blocks in a legacy frame, and lz4's own library reads none. They are allowed here because old
  releases of this package wrote data that does not compress like this, marked as in other frames, and `Reader` still reads it. -/
  | uncompressed {data enc out} : 0 < data.length → data.length ≤ legacyMax →
      LegacyBlocks enc out → LegacyBlocks (le 4 (2 ^ 31 + data.length) ++ (data ++ enc)) (data ++ out)

/-! ### A file -/
/-- `file` is frames one after another that can be read as `out`, and skippable ones, which add nothing. The format leaves that to decoders,
and lz4's own tool reads all of them. A legacy frame has no end mark. It ends where the file does, or where the next frame starts. -/
inductive Frames (dict : List Byte) : List Byte → List Byte → Prop
  | nil : Frames dict [] []
  | frame {f new file out} : Frame dict f new → Frames dict file out → Frames dict (f ++ file) (new ++ out)
  | legacy {enc new file out} : LegacyBlocks enc new → Frames dict file out → Frames dict (le 4 0x184C2102 ++ (enc ++ file)) (new ++ out)
  | skippable {k data file out} : k < 16 → data.length < 2 ^ 32 → Frames dict file out →
      Frames dict (le 4 (0x184D2A50 + k) ++ (le 4 data.length ++ (data ++ file))) out

/-- `file` is what a Linux kernel image holds: one legacy frame, and after it the size of `out`, modulo 2^32.
CHOICE: the format does not have that size. It is allowed here because the kernel's build appends it, and `Reader` reads such files. -/
def KernelImage (file out : List Byte) : Prop := ∃ enc, LegacyBlocks enc out ∧ file = le 4 0x184C2102 ++ (enc ++ le 4 out.length)

/-- `file` can be read as `out`. -/
def File (dict file out : List Byte) : Prop := Frames dict file out ∨ KernelImage file out
end Fmt
