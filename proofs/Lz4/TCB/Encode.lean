import Lz4.TCB.Block
/-! # What lz4's compressors must produce

**Trusted**: a proof about a compressor says only that it does this. `Enc.Valid.decode` proves that a `Valid` block decodes to `src`, so what
is left to read here is the format's rules about the end of a block. -/
namespace Fmt
open Lz4.Block (Byte)

def b (n : Nat) : Byte := BitVec.ofNat 8 n

/-- 4-bit field for a value: the value itself, or 15 meaning "more bytes follow". -/
def nib (n : Nat) : Nat := min n 15
/-- The extra bytes for value `n`: none below 15; else 255s, then one byte below 255. -/
def ext (n : Nat) : List Byte :=
  if n < 15 then [] else List.replicate ((n-15)/255) (b 255) ++ [b ((n-15)%255)]

/-- A sequence with a match: token, literal length, literals, offset LE, match length - 4. -/
def encSeq (lits : List Byte) (off mlen : Nat) : List Byte :=
  b (nib lits.length * 16 + nib (mlen-4)) :: (ext lits.length ++ (lits ++ (b (off%256) :: b (off/256) :: ext (mlen-4))))
/-- The last sequence: literals only. `low` is the unused low 4 bits. -/
def encLast (lits : List Byte) (low : Nat) : List Byte :=
  b (nib lits.length * 16 + low) :: (ext lits.length ++ lits)
end Fmt

namespace Lz4.Enc
open Lz4.Block (Byte)
open Fmt (encSeq encLast)

/-- `n` bytes of `src` from `a`. -/
def piece (src : List Byte) (a n : Nat) : List Byte := (src.drop a).take n

/-- `Seqs src enc a`: the bytes `enc` are sequences that stand for the first `a` bytes of `src`. Each sequence is the
literals from where the last one ended, up to `s`, and then a match of `m` bytes, equal to those `off` before them. -/
inductive Seqs (src : List Byte) : List Byte → Nat → Prop
  | nil : Seqs src [] 0
  | snoc {enc a s m off} : Seqs src enc a → a ≤ s →
      4 ≤ m → 1 ≤ off → off ≤ 65535 → off ≤ s →
      (∀ i, i < m → src.getD (s + i) 0 = src.getD (s + i - off) 0) →
      -- The format's rules for the end of a block: a match starts at least 12 bytes before it, and the last 5 are literals.
      s + 12 ≤ src.length → s + m + 5 ≤ src.length →
      Seqs src (enc ++ encSeq (piece src a (s - a)) off m) (s + m)

/-- `block` is a valid block that stands for `src`: sequences, and what is left of `src` as literals. -/
def Valid (src block : List Byte) : Prop := ∃ enc a, Seqs src enc a ∧ block = enc ++ encLast (src.drop a) 0

/-- `CompressBlockBound`. -/
def bound (n : Nat) : Nat := n + n / 255 + 16
end Lz4.Enc
