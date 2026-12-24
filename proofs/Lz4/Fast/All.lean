import Lz4.Fast.Output
/-! The whole of `compressBlockChunk` on the small machine. -/
namespace Lz4.Fast

variable {arch : Arch} {W : World} {src : List Byte} {M : Nat → Byte}

theorem search (c : Ctx W src M) (n : Nat) : ∀ enc a s, Srch arch W src enc M a s → W.stop < s.si + n →
    ∀ z, Copy W z → At arch W (Post W src M) (loop z) s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro enc a s h hn z y
  have L : LoopA arch W src M (Post W src M) s.si := fun enc' a' s' h' l => ih (W.stop + 1 - s'.si) (by have := h.hi; have := h'.hi; omega) enc' a' s' h' (by have := h'.hi; omega)
  exact loop1 c y (p := s.si) (fun s' h' l => L enc a s' h' l z y) (fun s' h' => match_found c (fun d q s'' h'' => fwd_done c L h'') h') h.f h.e h.lo h.hi (Nat.le_refl _) h.t

/-- What a call is given: `enc` is `dst[:di]`. -/
structure Pre (W : World) (src enc : List Byte) (M : Nat → Byte) (s : St) : Prop where
  c : Ctx W src M
  seqs : Enc.Seqs src enc W.anc
  di : W.di = enc.length
  fits : W.dlo + enc.length ≤ W.dhi
  bytes : ∀ i, i < enc.length → M (W.dlo + i) = enc.getD i 0
  anc : W.anc ≤ W.si
  lt : W.si < W.stop
  mem : s.m = M
  t : Tab (W.use = 0) s.t s.u W.si

/-- **`compressBlockChunk` on the small machine.** -/
theorem compress_ok {enc s} (h : Pre W src enc M s) : At arch W (Post W src M) .L_entry s := by
  have ⟨c, seqs, di, fits, bytes, anc, lt, mem, t⟩ := h
  have := c.shi'; have := c.shi; have := c.stop'; have := c.dhi'; have := c.dst
  have S := fun {s'} => search (arch := arch) c (W.stop + 1) enc W.anc s'
  zc
  all_goals
    uz; zs
    zj h
    · refine S ⟨⟨rfl, rfl, rfl, rfl, by first | exact rfl | trivial, ?_, ?_, rfl, ?_⟩, ⟨?_, rfl, fits, ?_, seqs⟩, anc, lt, t⟩ ?_ true ⟨fun _ => h, nofun⟩ <;> dsimp only <;> try omega
      · intro a _; rw [mem]
      · rw [mem]; exact bytes
    · refine .jmp (S ⟨⟨rfl, rfl, rfl, rfl, by first | exact rfl | trivial, ?_, ?_, rfl, ?_⟩, ⟨?_, rfl, fits, ?_, seqs⟩, anc, lt, t⟩ ?_ false ⟨nofun, fun _ => c.ul h⟩) <;> dsimp only <;> try omega
      · intro a _; rw [mem]
      · rw [mem]; exact bytes
#print axioms compress_ok
end Lz4.Fast
