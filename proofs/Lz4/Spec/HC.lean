import Lz4.Spec.Encode
/-! # What lz4's HC match finder, `hcNext16` and `hcNext32`, must do

Not trusted: it is between the proofs of the assembly and of the Go code. The assembly only finds matches and keeps two tables; Go
chooses among the matches and writes the block. -/
namespace Lz4.Hc
open Lz4.Block (Byte)

/-- A match of `len` bytes at `pos`, equal to those `off` before them. -/
structure Match where
  pos : Nat
  len : Nat
  off : Nat
  deriving Repr, DecidableEq

/-- It is a true copy, and obeys the format's limits and its rules for the end of a block. -/
structure Match.Ok (src : List Byte) (m : Match) : Prop where
  len : 4 ≤ m.len
  off1 : 1 ≤ m.off
  off2 : m.off ≤ 65535
  off3 : m.off ≤ m.pos
  eq : ∀ i, i < m.len → src.getD (m.pos + i) 0 = src.getD (m.pos + i - m.off) 0
  start : m.pos + 12 ≤ src.length
  end_ : m.pos + m.len + 5 ≤ src.length

/-- `ml` are matches in order: the first starts at `a` or later, each starts where the one before ends or later, and the last
ends at `e`. -/
inductive Matches (src : List Byte) : Nat → List Match → Nat → Prop
  | nil {a} : Matches src a [] a
  | cons {a m l e} : a ≤ m.pos → m.Ok src → Matches src (m.pos + m.len) l e → Matches src a (m :: l) e

/-- `hash[h]` is the last position added with hash `h`, or 0. `chain[p % 65536]` is the one before `p` with its hash, or 0. -/
structure Tabs where
  hash : Nat → Nat
  chain : Nat → Nat

/-- The hash of the 4 bytes of `src` at `p`: the top 16 bits of a 32-bit product. -/
def hashAt (src : List Byte) (p : Nat) : Nat :=
  ((src.getD p 0).toNat + 256 * ((src.getD (p + 1) 0).toNat + 256 * ((src.getD (p + 2) 0).toNat + 256 * (src.getD (p + 3) 0).toNat))) * 2654435761 % 4294967296 / 65536

/-- Each position in `hash` is in the entry for its hash. That is not so if a dictionary was changed after it was added. -/
def Tabs.Hashed (src : List Byte) (t : Tabs) : Prop := ∀ h, h < 65536 → t.hash h = 0 ∨ hashAt src (t.hash h) = h

/-- The tables hold the positions in `S`, all before `lim`. Following them from any entry goes back through `S`, for as long as
the positions are in the window. The `chain` entry of a position that was never added may be anything. -/
structure Tabs.Ok (t : Tabs) (S : Nat → Prop) (lim : Nat) : Prop where
  lt : ∀ p, S p → p < lim
  hash : ∀ h, h < 65536 → t.hash h = 0 ∨ S (t.hash h)
  chain : ∀ p, S p → lim ≤ p + 65536 → t.chain (p % 65536) = 0 ∨ (S (t.chain (p % 65536)) ∧ t.chain (p % 65536) < p)

/-- What a call returns: the matches, the last position that it searched, and the tables. -/
structure Found where
  ml : List Match
  searched : Nat
  t : Tabs

/-- What a call that was to search from `si`, for up to `room` matches, must return. `was` is that its tables were `Hashed`. -/
structure Found.Ok (was : Prop) (src : List Byte) (si low sn longest room : Nat) (f : Found) : Prop where
  ge : si ≤ f.searched
  lt : f.searched < sn
  /-- It searches later positions only if it was to find any match at all. -/
  at_ : longest ≠ 3 → f.searched = si
  /-- The tables have no position after it. -/
  tabs : ∃ S, f.t.Ok S (f.searched + 1)
  hashed : was → f.t.Hashed src
  size : f.ml.length ≤ room
  longer : ∀ m ∈ f.ml, longest < m.len ∧ m.pos ≤ f.searched
  /-- No match starts before `low`. If there are `room`, the last has at least 4 bytes from `searched` on. -/
  ml : ∃ e, Matches src low f.ml e ∧ (f.ml.length = room → f.searched + 4 ≤ e)
end Lz4.Hc
