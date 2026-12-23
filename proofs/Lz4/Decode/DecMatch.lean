import Lz4.Decode.Dec
/-! The spec in the decoder's steps, and the match side of a sequence. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length sequence sequences)
variable {arch : Arch}
variable {W : World} {M : Nat → Byte}

/-! ### The spec, step by step -/
section
variable (dict : List Byte) (cap : Nat)
/-- From `matchCheck`: `n` is the match length less 4. -/
def afterLen (n off : Nat) (src out : List Byte) : Option (List Byte × List Byte) :=
  if off = 0 ∨ off > dict.length + out.length ∨ out.length + (n + 4) > cap then none
  else some (src, Block.copyMatch dict off (n + 4) out)
/-- From `matchLen`. -/
def afterOff (nib off : Nat) (src out : List Byte) : Option (List Byte × List Byte) :=
  (length nib src).bind fun (n, r) => afterLen dict cap n off r out
/-- From `match`. -/
def afterMatch (nib : Nat) (src out : List Byte) : Option (List Byte × List Byte) :=
  match src with
  | [] => some ([], out)
  | [_] => none
  | lo :: hi :: src => afterOff dict cap nib (lo.toNat + 256 * hi.toNat) src out
/-- From `literalsChecked`. -/
def afterLit (nib lit : Nat) (src out : List Byte) : Option (List Byte × List Byte) :=
  if lit > src.length ∨ out.length + lit > cap then none
  else afterMatch dict cap nib (src.drop lit) (out ++ src.take lit)
theorem sequence_eq (t : Byte) (src out : List Byte) : sequence dict cap (t :: src) out =
    (length (t.toNat / 16) src).bind fun (n, r) => afterLit dict cap (t.toNat % 16) n r out := by
  simp only [sequence, Option.bind_eq_bind]
  congr 1
end

section
variable {dict : List Byte} {off : Nat}
theorem cm_length (n : Nat) (out : List Byte) : (Block.copyMatch dict off n out).length = out.length + n := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => rw [Block.copyMatch, ih]; simp; omega
theorem cm_add (a b : Nat) (out : List Byte) :
    Block.copyMatch dict off (a + b) out = Block.copyMatch dict off b (Block.copyMatch dict off a out) := by
  induction a generalizing out with
  | zero => simp [Block.copyMatch]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, Block.copyMatch, Block.copyMatch, ih]
theorem getD_app (x y : List Byte) (i : Nat) :
    (x ++ y).getD i 0 = if i < x.length then x.getD i 0 else y.getD (i - x.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]; split
  · next h => rw [List.getElem?_append_left h]
  · next h => rw [List.getElem?_append_right (by omega)]
/-- What was there stays. -/
theorem cm_lt (n : Nat) (out : List Byte) {i : Nat} (h : i < out.length) :
    (Block.copyMatch dict off n out).getD i 0 = out.getD i 0 := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => rw [Block.copyMatch, ih _ (by simp; omega), getD_app, ite_eq_left h]
/-- Each new byte is the one `off` before it. -/
theorem cm_ge (n : Nat) (out : List Byte) (h0 : 0 < off) (h1 : off ≤ dict.length + out.length) {i : Nat}
    (a : out.length ≤ i) (b : i < out.length + n) :
    (Block.copyMatch dict off n out).getD i 0 =
      if dict.length + i - off < dict.length then dict.getD (dict.length + i - off) 0
      else (Block.copyMatch dict off n out).getD (i - off) 0 := by
  induction n generalizing out with
  | zero => omega
  | succ n ih =>
    rw [Block.copyMatch]
    by_cases c : i = out.length
    · subst c
      rw [cm_lt _ _ (by simp), getD_app, ite_eq_right (by omega), Nat.sub_self, List.getD_cons_zero, getD_app,
        List.length_append]
      split
      · rfl
      · rw [cm_lt _ _ (by simp; omega), getD_app, ite_eq_left (by omega)]; congr 1; omega
    · exact ih _ (by simp; omega) (by simp; omega) (by simp; omega)

/-- The spec of a match in memory is the spec on lists, where the match starts in `dst`. -/
theorem spec_cm {m : Nat → Byte} {lo : Nat} {out : List Byte} (hb : ∀ i, i < out.length → m (lo + i) = out.getD i 0)
    (h0 : 0 < off) (h1 : off ≤ out.length) (n : Nat) :
    ∀ i, i < out.length + n → spec m (lo + out.length) off (lo + i) = (Block.copyMatch dict off n out).getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    unfold spec; split
    · next c =>
      rw [cm_ge n out h0 (by omega) (by omega) hi, ite_eq_right (by omega), ← ih (i - off) (by omega) (by omega)]
      congr 1; omega
    · next c => rw [cm_lt n out (by omega)]; exact hb i (by omega)
end

/-- What each part of a sequence is given: how the spec goes on after it (`P`), and that the code does the same. -/
structure Cont (arch : Arch) (W : World) (M : Nat → Byte) (dict : List Byte) (N : Nat)
    (P : Option (List Byte × List Byte) → St → Prop) : Prop where
  bufs : Bufs W
  none_ : P none = Post W M none
  dlen : W.klo + dict.length = W.khi
  dict : ∀ i, i < dict.length → M (W.klo + i) = dict.getD i 0
  next : ∀ r out (s : St), r.length < N → Dyn W M out s → Src W M s.si r →
    At arch W (P (some (r, out))) .L_next s
  loop : ∀ r out (s : St), r ≠ [] → r.length < N → Dyn W M out s → Src W M s.si r →
    At arch W (P (some (r, out))) .L_loop s
  done : ∀ out (s : St), Dyn W M out s → At arch W (P (some ([], out))) .L_done s

variable {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop}

/-- After a match that starts in `dst`. -/
theorem Dyn.matched {out} {s t : St} (h : Dyn W M out s) {off n : Nat} (h0 : 0 < off) (h1 : off ≤ out.length)
    (hn : out.length + n ≤ W.hi - W.lo) (cx : t.cx = s.cx) (dx : t.dx = s.dx) (bx : t.bx = s.bx) (r8 : t.r8 = s.r8)
    (r9 : t.r9 = s.r9) (ax : t.ax = s.ax + n) (hm : ∀ i, i < s.ax + n → t.m i = spec s.m s.ax off i)
    (hk : ∀ a, ¬ (W.lo ≤ a ∧ a < W.hi) → t.m a = s.m a) : Dyn W M (Block.copyMatch dict off n out) t := by
  have a1 := h.ax; have a2 := h.hi
  refine ⟨cx.trans h.cx, dx.trans h.dx, r8.trans h.r8, by rw [bx]; exact h.bx, by rw [r9]; exact h.r9,
    by rw [cm_length]; omega, by omega, fun a b => (hk a b).trans (h.keep a b), fun i hi => ?_⟩
  rw [cm_length] at hi
  rw [hm _ (by omega), a1]; exact spec_cm h.bytes h0 h1 n i hi

theorem matchExtLoop (ok : Bufs W) {out} {s : St} {X : Type} {P : Option X → St → Prop} (hP : P none = Post W M none)
    (F : Nat → List Byte → Option X) (B N : Nat) (hB : B < 144115188075855872) (h : Dyn W M out s)
    (hF : ∀ n r a b z c l, Src W M a r → r.length < N → n ≤ B →
      At arch W (P (F n r)) .L_matchCheck ({ s with si := a, r14 := n, r12 := b, zf := z, cf := c, lt := l })) :
    ∀ r acc a b z c l, Src W M a r → r.length ≤ N → acc + 255 * r.length ≤ B →
      At arch W (P ((lengthExt r).bind fun (n, r) => F (acc + n) r)) .L_matchExtLoop
        ({ s with si := a, r14 := acc, r12 := b, zf := z, cf := c, lt := l }) := by
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  have := ok.shi
  intro r
  induction r with
  | nil =>
    intro acc a b z c l hs hN hA
    have hl := hs.len; simp only [List.length_nil] at hl
    cases arch <;> (
    uz; zs; zj h1
    · rw [lengthExt_nil, Option.bind_none, hP]; exact corrupt keep
    · omega)
  | cons x r ih =>
    intro acc a b z c l hs hN hA
    have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl hN hA
    have hx : s.m a = x := (h.src ok hlo (by omega)).trans hs.head
    have xl := x.isLt
    cases arch <;> (
    uz; zs; zj h1
    · omega
    · z1; rw [le1, hx]; zs; zj h2
      · rw [lengthExt_255 h2, h2]
        have := ih (acc + 255) (a + 1) 255 (some (decide (255 = 255))) (some (decide (255 < 255))) (some (less 255 255)) hs.tail (by omega) (by omega)
        simp only [Option.bind_map, Function.comp_def, ← Nat.add_assoc] at this ⊢
        simpa using this
      · rw [lengthExt_end h2, Option.bind_some]
        exact .jmp (hF _ _ _ _ _ _ _ hs.tail (show r.length < N by omega) (by omega)))

/-- What `dict` does, for `matchLong`. -/
def DictOk (arch : Arch) (W : World) (M : Nat → Byte) (dict : List Byte) (N : Nat) (P : Option (List Byte × List Byte) → St → Prop) : Prop :=
  ∀ (s : St) out r n off, Dyn W M out s → Src W M s.si r → r.length < N → s.r14 = n + 4 → s.r10 = off →
    off < 65536 → s.r11 = out.length → out.length < off → s.ax + (n + 4) ≤ W.hi →
    At arch W (P (afterLen dict (W.hi - W.lo) n off r out)) .L_dict s

theorem matchLong (k : Cont arch W M dict N P) (hd : DictOk arch W M dict N P) {s : St} {out r n off} (h : Dyn W M out s)
    (hs : Src W M s.si r) (hr : r.length < N) (h14 : s.r14 = n + 4) (hn : n < 144115188075855872) (h10 : s.r10 = off)
    (h0 : 0 < off) (ho : off < 65536) :
    At arch W (P (afterLen dict (W.hi - W.lo) n off r out)) .L_matchLong s := by
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  have := k.bufs.dhi; have := k.bufs.low
  cases arch <;> (
  uz; zs; zj h1
  · rw [afterLen, ite_eq_left (by omega), k.none_]; exact corrupt keep
  zs; zj h2
  · exact hd _ _ _ _ _ (dy h) hs hr h14 h10 ho (by dsimp only; omega) (by omega) (by dsimp only; omega)
  · zs
    refine .jmp (copyMatch_in (D := s.ax) (off := off) (n := n + 4) _ ⟨h0, by omega, by omega, by omega, by omega, by omega⟩
      rfl ?_ h14 h10 ?_ fun t hax hm hsame => ?_)
    · dsimp only; omega
    · dsimp only; omega
    · rw [afterLen, ite_eq_right (by omega)]
      refine k.next _ _ _ hr (h.matched h0 (by omega) (by omega) hsame.cx hsame.dx hsame.bx hsame.r8 hsame.r9 hax hm
        fun a ha => hsame.m a (by omega)) ?_
      show Src W M t.si r
      rw [hsame.si]; exact hs)

theorem matchCheck (k : Cont arch W M dict N P) (hd : DictOk arch W M dict N P) {s : St} {out r n off} (h : Dyn W M out s)
    (hs : Src W M s.si r) (hr : r.length < N) (h14 : s.r14 = n) (hn : n < 144115188075855872) (h10 : s.r10 = off)
    (h0 : 0 < off) (ho : off < 65536) :
    At arch W (P (afterLen dict (W.hi - W.lo) n off r out)) .L_matchCheck s := by
  have ⟨cx, dx, r8, bx, r9, ax, hi, keep, bytes⟩ := h
  have := k.bufs.dhi; have := k.bufs.low
  cases arch <;> (
  uz; zs; zj h1
  · exact matchLong k hd (dy h) hs hr (by dsimp only; omega) hn h10 h0 ho
  zs; zj h2
  · exact matchLong k hd (dy h) hs hr (by dsimp only; omega) hn h10 h0 ho
  zs; zj h3
  · exact matchLong k hd (dy h) hs hr (by dsimp only; omega) hn h10 h0 ho
  zs; zj h4
  · exact matchLong k hd (dy h) hs hr (by dsimp only; omega) hn h10 h0 ho
  zs
  rw [afterLen, ite_eq_right (by omega)]
  have o0 := h0
  have hA : Agree s.m s.ax off s.m s.ax := by
    intro i hi; unfold spec; rw [dite_eq_right (by omega)]
  refine .jmp (k.next _ _ _ hr (h.matched (n := n + 4) h0 (by omega) (by omega) rfl rfl rfl rfl rfl ?_ ?_ ?_) hs)
  · dsimp only; omega
  · bytes Mul.one
  · intro a ha; dsimp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
end Lz4.Decode.Dec
