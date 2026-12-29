import Lz4.TCB.Block
/-! # The format as a relation, and what lz4's compressors must produce

**Trusted**: a proof about a compressor says only that it does this. `Enc.Valid.decode` proves that a `Valid` block decodes to `src`, so what
is left to read here is the format's rules about the end of a block. `Fmt.Block` says which outputs a block can be read as, written from
lz4's `doc/lz4_Block_format.md` and not from the decoder in `Block.lean`. -/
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

/-- `m` is a match: every byte of it equals the byte `off` positions earlier, where
positions run through dictionary, earlier output and `m` itself. -/
def IsMatch (dict out m : List Byte) (off : Nat) : Prop :=
  ∀ i, i < m.length → (dict ++ out ++ m)[dict.length + out.length + i]? =
                      (dict ++ out ++ m)[dict.length + out.length + i - off]?

/-- `enc` is a run of sequences with matches that takes the output from `out` to `fin`. -/
inductive Seqs (dict : List Byte) : List Byte → List Byte → List Byte → Prop
  | nil (out) : Seqs dict out [] out
  | cons {out lits m rest fin off} : 4 ≤ m.length → 1 ≤ off → off ≤ 65535 →
      off ≤ dict.length + (out ++ lits).length → IsMatch dict (out ++ lits) m off →
      Seqs dict (out ++ lits ++ m) rest fin →
      Seqs dict out (encSeq lits off m.length ++ rest) fin

/-- `block` can be read as `out`: it is sequences, then a last one of only literals. The format's other rules for the end of a block are left
out, so this has every block of the format and more. `Fmt.Block.unique` proves that no block can be read in two ways. -/
def Block (dict block out : List Byte) : Prop :=
  ∃ enc pre lits low, low < 16 ∧ Seqs dict [] enc pre ∧ block = enc ++ encLast lits low ∧ out = pre ++ lits
/-- NOT in the format: at least one sequence, and the block stops right after a match. -/
def StopsAfterMatch (dict block out : List Byte) : Prop :=
  block ≠ [] ∧ Seqs dict [] block out
end Fmt

namespace Lz4.Enc
open Lz4.Block (Byte)
open Fmt (encSeq encLast)

/-- `n` bytes of `src` from `a`. -/
def piece (src : List Byte) (a n : Nat) : List Byte := (src.drop a).take n

/-- `Seqs src k enc a`: the first `k` bytes of `src` are a dictionary, and the bytes `enc` are sequences that stand for those from
there up to `a`. Each sequence is the literals from where the last one ended, up to `s`, and then a match of `m` bytes, equal to those
`off` before them, which may be in the dictionary. -/
inductive Seqs (src : List Byte) (k : Nat) : List Byte → Nat → Prop
  | nil : Seqs src k [] k
  | snoc {enc a s m off} : Seqs src k enc a → a ≤ s →
      4 ≤ m → 1 ≤ off → off ≤ 65535 → off ≤ s →
      (∀ i, i < m → src.getD (s + i) 0 = src.getD (s + i - off) 0) →
      -- The format's rules for the end of a block: a match starts at least 12 bytes before it, and the last 5 are literals.
      s + 12 ≤ src.length → s + m + 5 ≤ src.length →
      Seqs src k (enc ++ encSeq (piece src a (s - a)) off m) (s + m)

/-- `block` is a valid block that stands for `src`, given `dict`: sequences, and what is left of `src` as literals. -/
def Valid (dict src block : List Byte) : Prop :=
  ∃ enc a, Seqs (dict ++ src) dict.length enc a ∧ block = enc ++ encLast ((dict ++ src).drop a) 0

/-- `CompressBlockBound`. -/
def bound (n : Nat) : Nat := n + n / 255 + 16
end Lz4.Enc
