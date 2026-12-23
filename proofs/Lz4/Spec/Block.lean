/-! # The LZ4 block format

What a block decodes to, byte by byte. A block is a series of sequences: a
token, literals to copy from the block, then a match, which repeats earlier
output. This follows lz4's `doc/lz4_Block_format.md`. CHOICE marks the one
place where that lets a decoder choose.

This file is trusted: a proof about the decoder says only that it does this. -/
namespace Lz4.Block

abbrev Byte := BitVec 8

/-- The rest of a length whose 4 bits in the token were 15: each byte is added,
up to and including the first that is not 255. Returns the sum and what follows.
`none` if the block ends first. -/
def lengthExt : List Byte → Option (Nat × List Byte)
  | [] => none
  | b :: rest =>
    if b.toNat = 255 then (lengthExt rest).map fun (n, rest) => (255 + n, rest)
    else some (b.toNat, rest)

/-- A length, from its 4 bits in the token. -/
def length (nibble : Nat) (src : List Byte) : Option (Nat × List Byte) :=
  if nibble = 15 then (lengthExt src).map fun (n, rest) => (15 + n, rest) else some (nibble, src)

/-- Append `n` bytes, each the one `off` before it. One at a time, so that a
match may repeat bytes that it wrote. The bytes before the output are `dict`'s. -/
def copyMatch (dict : List Byte) (off : Nat) : Nat → List Byte → List Byte
  | 0, out => out
  | n + 1, out =>
    let window := dict ++ out
    copyMatch dict off n (out ++ [window.getD (window.length - off) 0])

/-- One sequence: what is left of the block, and the output so far. `none` if
the block is malformed, or its output does not fit in `cap` bytes. -/
def sequence (dict : List Byte) (cap : Nat) (src out : List Byte) : Option (List Byte × List Byte) :=
  match src with
  | [] => none
  | token :: src => do
    let (lit, src) ← length (token.toNat / 16) src
    if lit > src.length ∨ out.length + lit > cap then none else
    let out := out ++ src.take lit
    match src.drop lit with
    -- The block ends after literals. The format says to ignore this token's match length.
    | [] => some ([], out)
    | [_] => none
    | lo :: hi :: src =>
      let off := lo.toNat + 256 * hi.toNat
      let (len, src) ← length (token.toNat % 16) src
      let len := len + 4
      -- An offset of 0 is invalid, as the format says.
      if off = 0 ∨ off > dict.length + out.length ∨ out.length + len > cap then none else
      some (src, copyMatch dict off len out)

/-- All sequences, to the end of the block.
CHOICE: the format restricts how a block ends: its last sequence is only
literals, the last 5 bytes of output are literals, and its last match starts at
least 12 bytes before the end. A decoder may reject a block that breaks these rules. This one
accepts it on purpose, even if it ends right after a match. -/
def sequences (dict : List Byte) (cap : Nat) : Nat → List Byte → List Byte → Option (List Byte)
  | _, [], out => some out
  | 0, _, _ => none
  | fuel + 1, src, out => (sequence dict cap src out).bind fun (src, out) => sequences dict cap fuel src out

/-- What `src` decodes to, given `dict` and room for `cap` bytes, which is
`len(dst)` in Go and not `cap(dst)`. No bytes at all is not a block. -/
def decode (dict : List Byte) (cap : Nat) (src : List Byte) : Option (List Byte) :=
  -- Each sequence takes at least one byte, so `src.length` of them are enough.
  if src = [] then none else sequences dict cap src.length src []

theorem lengthExt_lt {s n r} (h : lengthExt s = some (n, r)) : r.length < s.length := by
  induction s generalizing n r with
  | nil => cases h
  | cons b s ih =>
    simp only [lengthExt] at h; split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨n', r'⟩, h, e⟩ := h; cases e; have := ih h; simp only [List.length_cons]; omega
    · cases h; simp
theorem length_le {k s n r} (h : length k s = some (n, r)) : r.length ≤ s.length := by
  unfold length at h; split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨n', r'⟩, h, e⟩ := h; cases e; exact Nat.le_of_lt (lengthExt_lt h)
  · cases h; exact Nat.le_refl _

/-- Every sequence consumes some of the block, so `decode` never runs out of fuel. -/
theorem sequence_lt {d cap s o s' o'} (h : sequence d cap s o = some (s', o')) : s'.length < s.length := by
  unfold sequence at h
  split at h
  · cases h
  · next t s =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨l, s1⟩, h1, h⟩ := h
    have a := length_le h1
    dsimp only at h; split at h
    · cases h
    · split at h
      · cases h; simp
      · cases h
      · next lo hi s2 e =>
        have b := congrArg List.length e
        simp only [List.length_drop, List.length_cons] at b
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨n, s3⟩, h2, h⟩ := h
        have c := length_le h2
        dsimp only at h; split at h
        · cases h
        · cases h; simp only [List.length_cons]; omega

/-- "abc", then 5 bytes from 2 back. -/
example : decode [] 8 [0x31, 97, 98, 99, 2, 0] = some [97, 98, 99, 98, 99, 98, 99, 98] := by decide
/-- The same with one byte less room, and from 4 back, where there is nothing. -/
example : decode [] 7 [0x31, 97, 98, 99, 2, 0] = none := by decide
example : decode [] 8 [0x31, 97, 98, 99, 4, 0] = none := by decide
end Lz4.Block
