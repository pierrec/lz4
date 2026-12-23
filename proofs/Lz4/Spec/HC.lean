import Lz4.Spec.Encode
/-! # What lz4's HC match finder, `hcNext16` and `hcNext32`, must do

Trusted. The assembly only finds matches and keeps two tables; Go writes the block. `Lz4/Go/HC.lean` proves that this is
enough for `CompressBlockHC` to keep the promise of `Good`, in `Encode.lean`. -/
namespace Lz4.Hc
open Lz4.Block (Byte)

/-- A match of `len` bytes at `pos`, equal to those `off` before them. -/
structure Match where
  pos : Nat
  len : Nat
  off : Nat
  deriving Repr, DecidableEq

/-- `ml` are matches in order: the first starts at `a` or later, each starts where the one before ends or later, and the last
ends at `e`. Every one is a true copy, and obeys the format's limits and its rules for the end of a block. -/
inductive Matches (src : List Byte) : Nat → List Match → Nat → Prop
  | nil {a} : Matches src a [] a
  | cons {a p n off l e} : a ≤ p → 4 ≤ n → 1 ≤ off → off ≤ 65535 → off ≤ p →
      (∀ i, i < n → src.getD (p + i) 0 = src.getD (p + i - off) 0) →
      p + 12 ≤ src.length → p + n + 5 ≤ src.length →
      Matches src (p + n) l e → Matches src a (⟨p, n, off⟩ :: l) e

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

/-- The first position that Go adds next, after a call that found `ml` and stopped at `pos`. -/
def lim (ml : List Match) (pos : Nat) : Nat := if ml.length = 64 then (ml.getLast?.map (·.pos + 1)).getD pos else pos

/-- What a call returns: the matches, where it stopped, and the tables. -/
abbrev Next := List Byte → Tabs → (start si anchor sn depth : Nat) → (runAt : Int) → List Match × Nat × Tabs

/-- **What the assembly must do**, for `src` of up to `max` bytes: 65,536 for `hcNext16` and 2^31 - 1 for `hcNext32`. -/
def NextOk (max : Nat) (next : Next) : Prop :=
  ∀ src t S start si anchor sn depth runAt, src.length ≤ max → sn + 14 ≤ src.length → t.Ok S start →
    start ≤ si → anchor ≤ si → si ≤ 2 * src.length → 1 ≤ depth →
    match next src t start si anchor sn depth runAt with
    | (ml, pos, t') => ∃ e, ml.length ≤ 64 ∧ Matches src anchor ml e ∧ e ≤ pos ∧ si ≤ pos ∧ (ml ≠ [] → si < pos) ∧
        -- So it is never negative to Go, which reads it as signed.
        pos ≤ 2 * src.length ∧
        -- It is done, or `ml` is full, or it stopped at what may be a run, which is not one that Go said to pass over.
        (sn ≤ pos ∨ (ml.length = 64 ∧ pos = e) ∨ (ml.length < 64 ∧ (pos : Int) ≠ runAt)) ∧
        (pos < sn → ∃ S', t'.Ok S' (lim ml pos))
end Lz4.Hc
