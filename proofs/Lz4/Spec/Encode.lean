import Lz4.Spec.Format
/-! # What lz4's `Fast` compressor must produce

Trusted: a proof about the compressor says only that it does this. `encSeq` and `encLast`, in `Format.lean`, are the bytes
of one sequence, as the format document gives them. -/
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

/-- What `CompressBlock` returns: a block, `0, nil` for "not worth it", or an error. -/
inductive Result | block (b : List Byte) | incompressible | short

/-- **What is promised** for `len(dst) = cap`: a block that it returns is valid, stands for `src` and fits. It returns no
block only if `dst` is smaller than `CompressBlockBound`. -/
def Good (src : List Byte) (cap : Nat) : Result → Prop
  | .block b => Valid src b ∧ b.length ≤ cap
  | .incompressible | .short => cap < bound src.length

/-! ## The assembly's part -/
/-- The hash table: 65,536 positions modulo 2^16, and which are in use. -/
structure Table where
  pos : Nat → Nat
  used : Nat → Bool

/-- Between calls of `compressBlockChunk`: `dst[:di]`, `si`, `anchor` and the table. -/
structure State where
  out : List Byte
  si : Nat
  anchor : Nat
  t : Table

/-- What holds before and after each call. -/
structure Inv (src : List Byte) (cap : Nat) (s : State) : Prop where
  seqs : Seqs src s.out s.anchor
  fits : s.out.length ≤ cap
  anchor : s.anchor ≤ s.si
  /-- No entry is ahead of `si`, or the assembly would read before `src`. -/
  table : ∀ h, h < 65536 → s.t.used h = true → s.t.pos h ≤ s.si

/-- **What the assembly must do** on `si < stop ≤ len(src) - 14`: reach `stop` with `Inv` still true, or return -1 (`none`)
because `dst` is smaller than `CompressBlockBound`. The limit on `si`, and so on `anchor`, means that they are never negative to
Go, which reads them as signed. -/
def ChunkOk (chunk : List Byte → Nat → Nat → State → Option State) : Prop :=
  ∀ src cap stop s, Inv src cap s → s.si < stop → stop + 14 ≤ src.length →
    match chunk src cap stop s with
    | some s' => Inv src cap s' ∧ stop ≤ s'.si ∧ s'.si ≤ 2 * src.length
    | none => cap < bound src.length
end Lz4.Enc
