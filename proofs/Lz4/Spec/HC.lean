import Lz4.Spec.Encode
/-! # What lz4's HC match finder, `hcNext16` and `hcNext32`, must do

Trusted. The assembly only finds matches and keeps two tables; Go chooses among the matches and writes the block. `Lz4/Go/HC.lean`
proves that this is enough for `CompressBlockHC` to keep the promise of `Good`, in `Encode.lean`. -/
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

/-- What a call that was to search from `si`, for up to `room` matches, must return. -/
structure Found.Ok (src : List Byte) (si low sn longest room : Nat) (f : Found) : Prop where
  ge : si ≤ f.searched
  lt : f.searched < sn
  /-- It searches later positions only if it was to find any match at all. -/
  at_ : longest ≠ 3 → f.searched = si
  /-- The tables have no position after it. -/
  tabs : ∃ S, f.t.Ok S (f.searched + 1)
  size : f.ml.length ≤ room
  longer : ∀ m ∈ f.ml, longest < m.len ∧ m.pos ≤ f.searched
  /-- No match starts before `low`. If there are `room`, the last has at least 4 bytes from `searched` on. -/
  ml : ∃ e, Matches src low f.ml e ∧ (f.ml.length = room → f.searched + 4 ≤ e)

/-- **What the assembly must do**, for `src` of up to `max` bytes: 65,536 for `hcNext16` and 2^31 - 1 for `hcNext32`. `start` is
the first position that is not in the tables, and `depth` the most candidates to compare. -/
def NextOk (max : Nat) (next : List Byte → Tabs → (start si low sn longest depth room : Nat) → Found) : Prop :=
  ∀ src t S start si low sn longest depth room, src.length ≤ max → sn + 14 ≤ src.length → t.Ok S start →
    start ≤ si → low ≤ si → si < sn → 3 ≤ longest → low + longest + 5 ≤ src.length → 1 ≤ depth → 1 ≤ room → (longest ≠ 3 → room = 1) →
    (next src t start si low sn longest depth room).Ok src si low sn longest room
end Lz4.Hc
