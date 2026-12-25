import Lz4.Decode.DecLit
/-! All of lz4's decodeBlock does what `Lz4.Block.decode` says. -/
namespace Lz4.Decode.Dec
open Lz4.Block (lengthExt length sequence sequences decode)
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop}

/-- After 16 or 48 bytes from `A`, of which `c` are literals. -/
theorem lits_dyn (B : Bufs W) {s : St} {out r A c w m} (h : Dyn W M out s) (hs : Src W M A r) (hc : c ≤ r.length) (hw : c ≤ w)
    (hf : s.ax + w ≤ W.hi) (hm : Cpd s.m m s.ax A w) (u : St) (cx : u.cx = s.cx) (dx : u.dx = s.dx) (bx : u.bx = s.bx) (r8 : u.r8 = s.r8)
    (r9 : u.r9 = s.r9) (ax : u.ax = s.ax + c) (um : u.m = m) : Dyn W M (out ++ r.take c) u := by
  have := h.ax; have := h.og; have := hs.lo; have := hs.len
  subst um
  refine h.app (c := c) (by simp; omega) (by omega) cx dx bx r8 r9 ax ?_ ?_ ?_ ?_
  · intro i hi; rw [getD_app, ite_eq_left hi]
  · intro i h1 h2; rw [hm, ite_eq_right (by omega)]
  · intro i hi
    rw [hm, ite_eq_left (by omega), Nat.add_sub_cancel_left, getD_app, ite_eq_right (by omega), Nat.add_sub_cancel_left, hs.take hi hc,
      ← h.src B (by omega) (by omega)]
  · intro i hi; rw [hm, ite_eq_right (by omega)]

theorem slow (k : Cont arch W M dict N P) {s : St} {out r a c} {t : Byte} (h : Dyn W M out s) (hs : Src W M a (t :: r))
    (hr : r.length < N) (hsi : s.si = a + 3) (hdi : s.di = t.toNat) (h14 : s.r14 = c) (hc : c < 15) :
    At arch W (P (afterLit dict (W.hi - W.lo) (t.toNat % 16) c r out)) .L_slow s := by
  have hl := hs.len; have := k.bufs.shi
  cases arch <;> (
  uz; zs
  exact .jmp (literalsChecked k (dy h) (hs.tail.at (by dsimp only; omega)) hr hdi h14 (by omega)))

/-- At most 14 literals. -/
theorem short (k : Cont arch W M dict N P) {s : St} {out r a c} {t : Byte} (h : Dyn W M out s) (hs : Src W M a (t :: r))
    (hr : r.length < N) (hsi : s.si = a + 3) (hdi : s.di = t.toNat) (h14 : s.r14 = c) (hc : c < 15) (h1 : s.ax < s.bx)
    (h2 : s.si < s.r9) : At arch W (P (afterLit dict (W.hi - W.lo) (t.toNat % 16) c r out)) .L_short s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := k.bufs
  have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl
  obtain ⟨lo, hi', x, y, r', er⟩ := four (l := r.drop c) (by simp only [List.length_drop]; omega)
  have rl : r'.length + 4 + c = r.length := by
    have := congrArg List.length er; simp only [List.length_drop, List.length_cons] at this; omega
  have hs2 : Src W M (a + 1 + c) (lo :: hi' :: x :: y :: r') := er ▸ hs.tail.drop c (by omega)
  rw [afterLit, ite_eq_right (by omega), er]
  cases arch <;> (
  uz; zm
  refine Runs.cutC (m0 := s.m) (D := s.ax) (a := a + 1) (k := 16) (by cpz) ?_
  intro m cp; dsimp only
  have hd := lits_dyn k.bufs h hs.tail (c := c) (by omega) (by omega) (by omega) cp
  have ex : m (a + 1 + c + 2) = x := ((hd { s with ax := s.ax + c, m := m } rfl rfl rfl rfl rfl rfl rfl).src k.bufs (by omega) (by omega)).trans
    hs2.tail.tail.head
  zs
  exact .jmp (offset_ k (p := a + 1 + c) (hd _ rfl rfl rfl rfl rfl (by dsimp only; omega) rfl) hs2 (by dsimp only; omega) (by omega)
    (by dsimp only; rw [and15]; omega) (by omega) (by dsimp only; rw [le1, show s.si + s.r14 = a + 1 + c + 2 by omega, ex])
    (by dsimp only; omega)))

theorem litExt (k : Cont arch W M dict N P) {s : St} {out r a} {t : Byte} (h : Dyn W M out s) (hs : Src W M a (t :: r))
    (hr : r.length < N) (hsi : s.si = a + 3) (hdi : s.di = t.toNat) (h14 : s.r14 = 15) :
    At arch W (P ((lengthExt r).bind fun (n, r) => afterLit dict (W.hi - W.lo) (t.toNat % 16) (15 + n) r out)) .L_litExt s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have := k.bufs.shi; have hl := hs.len; simp only [List.length_cons] at hl
  rw [← h14]
  cases arch <;> (
  uz; zs
  exact .jmp (litExtLoop (P := P) (s := s) k.bufs k.none_ (fun n r => afterLit dict (W.hi - W.lo) (t.toNat % 16) n r out)
    144115188075855871 r.length (by omega) h
    (fun n r' a b z c l hs' hr' hn' => literalsChecked k (dy h) hs' (by omega) hdi rfl (by omega))
    r s.r14 (s.si - 2) s.r12 _ _ _ (hs.tail.at (by omega)) (Nat.le_refl _) (by omega)))

set_option maxHeartbeats 1000000 in
/-- 15 to 48 literals. -/
theorem lit15 (k : Cont arch W M dict N P) {s : St} {out r a} {t : Byte} (h : Dyn W M out s) (hs : Src W M a (t :: r))
    (hr : r.length < N) (hsi : s.si = a + 3) (hdi : s.di = t.toNat) (h14 : s.r14 = 15) :
    At arch W (P ((lengthExt r).bind fun (n, r) => afterLit dict (W.hi - W.lo) (t.toNat % 16) (15 + n) r out)) .L_lit15 s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := k.bufs
  have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl
  cases arch <;> (
  uz; zs; zj h1
  · exact litExt k (dy h) hs hr hsi hdi h14
  zs; zj h2
  · exact litExt k (dy h) hs hr hsi hdi h14
  obtain ⟨b, r, rfl⟩ : ∃ b r', r = b :: r' := by
    cases r with
    | nil => simp only [List.length_nil] at hl; omega
    | cons b r => exact ⟨b, r, rfl⟩
  have eb : s.m (a + 1) = b := (h.src k.bufs (by omega) (by omega)).trans hs.tail.head
  have bl := b.isLt
  z1; rw [show s.si - 2 = a + 1 by omega, le1, eb]; zs; zj h3
  · exact litExt k (dy h) hs hr hsi hdi h14
  simp only [List.length_cons] at hl hr
  rw [lengthExt_end (by omega), Option.bind_some]; dsimp only
  generalize hc : 15 + b.toNat = c
  obtain ⟨lo, hi', x, y, r', er⟩ := four (l := r.drop c) (by simp only [List.length_drop]; omega)
  have rl : r'.length + 4 + c = r.length := by
    have := congrArg List.length er; simp only [List.length_drop, List.length_cons] at this; omega
  have hs2 : Src W M (a + 2 + c) (lo :: hi' :: x :: y :: r') := er ▸ hs.tail.tail.drop c (by omega)
  rw [afterLit, ite_eq_right (by omega), er]
  zm
  refine Runs.cutC (m0 := s.m) (D := s.ax) (a := a + 2) (k := 48) (by cpz) ?_
  intro m cp; dsimp only
  have hd := lits_dyn k.bufs h hs.tail.tail (c := c) (by omega) (by omega) (by omega) cp
  have ex : m (a + 2 + c + 2) = x := ((hd { s with ax := s.ax + c, m := m } rfl rfl rfl rfl rfl rfl rfl).src k.bufs (by omega) (by omega)).trans
    hs2.tail.tail.head
  zs
  exact .jmp (offset_ k (p := a + 2 + c) (hd _ rfl rfl rfl rfl rfl (by dsimp only; omega) rfl) hs2 (by dsimp only; omega) (by omega)
    (by dsimp only; rw [and15]; omega) (by omega) (by dsimp only; rw [le1, show s.si + (b.toNat + 16) = a + 2 + c + 2 by omega, ex])
    (by dsimp only; omega)))

/-- One sequence, whose token is loaded. -/
theorem head_ (k : Cont arch W M dict N P) {s : St} {out r a} {t : Byte} (h : Dyn W M out s) (hs : Src W M a (t :: r))
    (hr : r.length < N) (hsi : s.si = a + 3) (hdi : s.di = t.toNat) :
    Runs (machine W.env) (code arch) (P (sequence dict (W.hi - W.lo) (t :: r) out)) (nx arch) s := by
  have tl := t.isLt; have hl := hs.len; have := k.bufs.shi
  rw [sequence_eq]
  have e1 (q : 240 ≤ t.toNat) : length (t.toNat / 16) r = (lengthExt r).map fun (n, rest) => (15 + n, rest) := by
    unfold length; rw [ite_eq_left (by omega)]
  have e2 (q : ¬ 240 ≤ t.toNat) : length (t.toNat / 16) r = some (t.toNat / 16, r) := by unfold length; rw [ite_eq_right (by omega)]
  cases arch <;> (
  dsimp only [nx, nx.rest]; zs; zj h1
  · rw [e1 (by omega), Option.bind_map]; exact lit15 k (dy h) hs hr hsi hdi (by dsimp only; omega)
  rw [e2 (by omega), Option.bind_some]; dsimp only
  zs; zj h2
  · exact slow k (dy h) hs hr hsi hdi (by dsimp only; omega) (by omega)
  zs; zj h3
  · exact short k (dy h) hs hr hsi hdi (by dsimp only; omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
  · exact .jmp (slow k (dy h) hs hr hsi hdi (by dsimp only; omega) (by omega)))

/-- `loop` loads the token. -/
theorem loop_ (B : Bufs W) {Q : St → Prop} {s : St} {out r} {t : Byte} (h : Dyn W M out s) (hs : Src W M s.si (t :: r))
    (go : ∀ u : St, Dyn W M out u → u.si = s.si + 3 → u.di = t.toNat → Runs (machine W.env) (code arch) Q (nx arch) u) :
    At arch W Q .L_loop s := by
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have hl := hs.len; have hlo := hs.lo; simp only [List.length_cons] at hl; have := B.shi
  have ht : s.m s.si = t := (h.src B hlo (by omega)).trans hs.head
  cases arch <;> (
  uz; z1; rw [le1, ht]; z1; exact go _ (dy h) rfl rfl)

/-- All sequences, from one whose token is loaded. -/
theorem heads (B : Bufs W) (hk : W.klo + dict.length = W.khi) (hd : ∀ i, i < dict.length → M (W.klo + i) = dict.getD i 0) (n : Nat) :
    ∀ t r out (s : St) a, r.length < n → Dyn W M out s → Src W M a (t :: r) → s.si = a + 3 → s.di = t.toNat →
      Runs (machine W.env) (code arch) (Post W M (sequences dict (W.hi - W.lo) n (t :: r) out)) (nx arch) s := by
  induction n with
  | zero => intro t r out s a h1; omega
  | succ n ih =>
    have fin : ∀ out (s : St), Dyn W M out s →
        At arch W (Post W M (sequences dict (W.hi - W.lo) n [] out)) .L_done s := by
      intro out s h
      rw [show sequences dict (W.hi - W.lo) n [] out = some out by cases n <;> rfl]
      exact done B h
    have k : Cont arch W M dict (n + 1) (fun o => Post W M (o.bind fun (r, out) => sequences dict (W.hi - W.lo) n r out)) :=
      { bufs := B, none_ := rfl, dlen := hk, dict := hd
        nx := fun t r out s a h1 h2 h3 h4 h5 => ih t r out s a (by omega) h2 h3 h4 h5
        done := fin
        next := fun r out s h2 h3 h4 => by
          have hl := h4.len
          have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h3
          have := B.shi
          cases arch <;> (
          uz; zs; zj h1
          · match r, h2, h4, hl with
            | [], _, _, hl => simp only [List.length_nil] at hl; omega
            | t :: r, h2, h4, _ =>
              simp only [List.length_cons] at h2
              exact loop_ B (dy h3) h4 fun u hu h5 h6 => ih t r out u s.si (by omega) hu h4 h5 h6
          · have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; exact .jmp (fin _ _ (dy h3))) }
    intro t r out s a h1 h2 h3 h4 h5
    exact head_ k h2 h3 h1 h4 h5

/-- `decodeBlock` stops, reads and writes only where it may, and returns and leaves what the spec says. `pre` is `dict`, if `dst` comes right
after it. -/
theorem decodeBlock_ok (B : Bufs W) {src dict pre : List Byte} (s : St) (hs : Src W s.m W.slo src)
    (hk : W.klo + dict.length = W.khi) (hd : ∀ i, i < dict.length → s.m (W.klo + i) = dict.getD i 0)
    (hp : W.lo + pre.length = W.org) (hb : ∀ i, i < pre.length → s.m (W.lo + i) = pre.getD i 0) :
    At arch W (Post W s.m (if src = [] then none else sequences dict (W.hi - W.lo) src.length src pre)) .L_entry s := by
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := B
  have hl := hs.len
  unfold Hist at hist
  obtain ⟨z, hz⟩ : ∃ z, z = arch := ⟨_, rfl⟩
  cases arch <;> (
  uz; zs; zj h1
  · have : src = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact corrupt fun _ _ => rfl
  have hne : src ≠ [] := by intro e; subst e; simp only [List.length_nil] at hl; omega
  rw [ite_eq_right hne]
  have go : ∀ t : St, t.cx = W.lo → t.dx = W.hi → t.r8 = W.shi → (t.bx = 0 ∨ t.bx + 32 = W.hi) →
      t.ax = W.org → t.si = W.slo → t.m = s.m →
      At z W (Post W s.m (sequences dict (W.hi - W.lo) src.length src pre)) .L_dstShort t := by
    intro t cx dx r8 bx ax si m
    have fin : ∀ u : St, u.cx = t.cx → u.dx = t.dx → u.r8 = t.r8 → u.bx = t.bx → u.ax = t.ax →
        u.si = t.si → u.m = t.m → (u.r9 = 0 ∨ u.r9 + 15 = W.shi) →
        At z W (Post W s.m (sequences dict (W.hi - W.lo) src.length src pre)) .L_srcShort u := by
      intro u ucx udx ur8 ubx uax usi um ur9
      subst hz; uz
      have D : Dyn W s.m pre u := by
        refine ⟨by omega, by omega, by omega, by omega, ur9, by omega, by omega, by omega, ?_, ?_⟩
        · intro a _; rw [um, m]
        · intro i hi; rw [um, m]; exact hb i hi
      match src, hne, hs with
      | x :: r, _, hs =>
        exact .jmp (loop_ B D (hs.at (usi.trans si)) fun u' hu h5 h6 => heads B hk hd _ x r pre u' u.si (Nat.lt_succ_self _) hu (hs.at (usi.trans si)) h5 h6)
    subst hz; uz; zs; zj h2
    · exact fin _ rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    · zs; exact .jmp (fin _ rfl rfl rfl rfl rfl rfl rfl (.inr (by dsimp only; omega)))
  have ap : ∀ t : St, t.cx = W.lo → t.dx = W.hi → t.r8 = W.shi → t.ax = W.org → t.si = W.slo → t.m = s.m →
      At z W (Post W s.m (sequences dict (W.hi - W.lo) src.length src pre)) .L_apart t := by
    intro t cx dx r8 ax si m
    subst hz; uz; zs; zj h2
    · exact go _ cx dx r8 (.inl rfl) ax si m
    · zs; exact .jmp (go _ cx dx r8 (.inr (by dsimp only; omega)) ax si m)
  subst hz; zs; zj h2
  · exact ap _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl
  · zs; exact .jmp (ap _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl))

/-- The assumptions can be met: 6 bytes of `src`, 5 of `dict` and 8 of `dst`, and the same with `dst` right after `dict`. -/
example : Bufs ⟨4096, 4096, 4104, 8192, 8198, 4104, 4109, true, true⟩ := by
  constructor <;> (try unfold Hist) <;> dsimp only <;> omega
example : Bufs ⟨4096, 4101, 4109, 8192, 8198, 4096, 4096, true, true⟩ := by
  constructor <;> (try unfold Hist) <;> dsimp only <;> omega
#print axioms decodeBlock_ok
end Lz4.Decode.Dec
