import Lz4.Spec.HC
/-! # What Go must give each assembly function, and what it gets back

Not trusted: `Lz4/Go/Trusted.lean` connects the proofs of the assembly and of the Go code by way of it.

In Go's terms: its slices and arrays are lists, and its `int`s integers, with no memory or addresses. A call gives new lists for what it
may write. `Lz4/Go/Call.lean` proves that this follows from `Contract.lean`, given only where the arguments are and what is apart: `EAt`,
`HAt`, and all of `FPre`. -/
namespace Lz4
open Lz4.Block (Byte)

/-- `decodeBlock(dst, src, dict)` returned `n`, and left `dst'`, `src'` and `dict'`. It asks for nothing. -/
structure Block.Decoded (dst src dict dst' src' dict' : List Byte) (n : Int) : Prop where
  sameSrc : src' = src
  sameDict : dict' = dict
  len : dst'.length = dst.length
  result : match Block.decode dict dst.length src with
    | some out => n = out.length ∧ out.length ≤ dst.length ∧ dst'.take out.length = out
    | none => n = -1

namespace Enc
/-- What the compressor works on. `inUse` may be nil. -/
structure Vars where
  dst : List Byte
  src : List Byte
  table : List Nat
  inUse : Option (List Nat)
def Vars.state (g : Vars) (si di anchor : Nat) : State where
  out := g.dst.take di
  si := si
  anchor := anchor
  t := { pos := fun h => g.table.getD h 0
         used := fun h => match g.inUse with | none => true | some u => (u.getD (h / 32) 0).testBit (h % 32) }

/-- What holds before and after each call: `Inv`, and the sizes of the arrays. A call also asks for `si < stop` and `stop + 14 ≤ len(src)`. -/
structure Vars.Ok (g : Vars) (si di anchor : Int) : Prop where
  inv : Inv g.src g.dst.length (g.state si.toNat di.toNat anchor.toNat)
  si0 : 0 ≤ si
  di0 : 0 ≤ di
  anchor0 : 0 ≤ anchor
  dile : di ≤ g.dst.length
  table : g.table.length = 65536
  inUse : ∀ u ∈ g.inUse, u.length = 2048

/-- A call with `g` and `stop` returned `si`, `di` and `anchor`, and left `g'`. -/
structure Vars.Chunk (g g' : Vars) (stop si di anchor : Int) : Prop where
  same : g'.src = g.src
  len : g'.dst.length = g.dst.length
  table : g'.table.length = g.table.length
  inUse : g'.inUse.map List.length = g.inUse.map List.length
  short : di < 0 → g.dst.length < bound g.src.length
  ok : 0 ≤ di → g'.Ok si di anchor ∧ stop ≤ si ∧ si ≤ 2 * g.src.length
end Enc

namespace Hc
/-- What the match finder works on: `seqs` is all of the list that it may write. -/
structure Vars where
  src : List Byte
  hash : List Nat
  chain : List Nat
  seqs : List Match
def Vars.tabs (g : Vars) : Tabs := ⟨fun h => g.hash.getD h 0, fun p => g.chain.getD p 0⟩

/-- What a call asks for, with entries of `w` bytes. `room` is its last argument, a size in bytes. -/
structure Vars.Ok (w : Nat) (g : Vars) (start si low sn longest depth room : Int) : Prop where
  max : g.src.length ≤ if w = 2 then 65536 else 2147483647
  sn' : sn + 14 ≤ g.src.length
  tabs : ∃ S, g.tabs.Ok S start.toNat
  start0 : 0 ≤ start
  st : start ≤ si
  low0 : 0 ≤ low
  lo : low ≤ si
  si' : si < sn
  l3 : 3 ≤ longest
  l5 : low + longest + 5 ≤ g.src.length
  d1 : 1 ≤ depth
  room' : room = 12 * g.seqs.length
  r1 : 1 ≤ g.seqs.length
  r2 : longest ≠ 3 → g.seqs.length = 1

/-- A call with `g` returned `size` and `searched`, and left `g'`. The first result is the size of `k` matches. -/
structure Vars.Next (g g' : Vars) (si low sn longest size searched : Int) : Prop where
  same : g'.src = g.src
  hash : g'.hash.length = g.hash.length
  chain : g'.chain.length = g.chain.length
  seqs : g'.seqs.length = g.seqs.length
  searched0 : 0 ≤ searched
  found : ∃ k : Nat, k ≤ g.seqs.length ∧ size = 12 * k ∧
    Found.Ok (g.tabs.Hashed g.src) g.src si.toNat low.toNat sn.toNat longest.toNat g.seqs.length ⟨g'.seqs.take k, searched.toNat, g'.tabs⟩
end Hc
end Lz4
