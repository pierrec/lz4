import Lz4.Fast.Extend
import Lz4.Go.Fast
/-! Writing a sequence: what is written is always the first part of the whole encoding `F`. -/
namespace Lz4.Fast
open Fmt (b nib ext encSeq)
open Lz4.Enc (piece)

variable {arch : Arch} {W : World} {src : List Byte} {M : Nat → Byte} {Q : St → Prop}

/-- `out` is written and `rest` is still to come. `F` stands for the first `E` bytes of `src`. -/
structure Out (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (F : List Byte) (E d : Nat) (out rest : List Byte) (s : St) : Prop where
  f : Fix arch W src M s
  seqs : Enc.Seqs src 0 F E
  off : s.off = d
  si : s.si = E
  r10 : s.r10 = W.dlo + out.length
  r12 : lim arch s = W.dhi
  fits : W.dlo + out.length ≤ W.dhi
  bytes : ∀ i, i < out.length → s.m (W.dlo + i) = out.getD i 0
  t : Tab (W.use = 0) s.t s.u E
  eq : out ++ rest = F

/-- `l` is added by a store that leaves `out` alone. -/
theorem Out.push {F E d out l rest} {s s' : St} (h : Out arch W src M F E d out (l ++ rest) s) (f : Fix arch W src M s') (o : s'.off = s.off) (i : s'.si = s.si)
    (r : s'.r10 = s.r10 + l.length) (r2 : lim arch s' = lim arch s) (t : s'.t = s.t) (u : s'.u = s.u) (hf : s.r10 + l.length ≤ W.dhi)
    (old : ∀ i, i < out.length → s'.m (W.dlo + i) = s.m (W.dlo + i)) (new : ∀ j, j < l.length → s'.m (W.dlo + out.length + j) = l.getD j 0) :
    Out arch W src M F E d (out ++ l) rest s' := by
  have hr := h.r10
  refine ⟨f, h.seqs, o.trans h.off, i.trans h.si, ?_, r2.trans h.r12, ?_, ?_, by rw [t, u]; exact h.t, by rw [List.append_assoc]; exact h.eq⟩
  · rw [r, hr, List.length_append]; omega
  · rw [List.length_append]; omega
  · intro i hi
    rw [List.length_append] at hi
    rw [getD_app]; split
    · next g => rw [old i g]; exact h.bytes i g
    · next g => rw [← new (i - out.length) (by omega)]; congr 1; omega

theorem Fix.put {s} (h : Fix arch W src M s) {x w v} (h1 : W.dlo ≤ x) (h2 : x + w ≤ W.dhi) :
    ∀ a, ¬ (W.dlo ≤ a ∧ a < W.dhi) → put s.m x w v a = M a := by
  intro a ha; rw [put_out (by omega)]; exact h.keep a ha

/-- A store of one byte. -/
theorem Out.one {F E d out x rest} {s s' : St} (h : Out arch W src M F E d out (x :: rest) s) (hl : s.r10 < W.dhi) (m : ∃ v, s'.m = put s.m s.r10 1 v ∧ v 0 = x) 
    (f : (∀ a, ¬ (W.dlo ≤ a ∧ a < W.dhi) → s'.m a = M a) → Fix arch W src M s') (o : s'.off = s.off) (i : s'.si = s.si)
    (r : s'.r10 = s.r10 + 1) (r2 : lim arch s' = lim arch s) (t : s'.t = s.t) (u : s'.u = s.u) :
    Out arch W src M F E d (out ++ [x]) rest s' := by
  obtain ⟨v, m, hv⟩ := m
  have hr := h.r10
  refine Out.push (l := [x]) h (f ?_) o i r r2 t u hl ?_ ?_
  · rw [m]; exact h.f.put (by omega) hl
  · intro i hi; rw [m, put_out (by omega)]
  · intro j hj
    have : j = 0 := by simp at hj; omega
    subst this
    rw [m, put_in (by omega) (by omega), ← hv]; congr 1; omega

theorem Out.le {F E d out rest} {s : St} (h : Out arch W src M F E d out rest s) : out.length + rest.length = F.length := by
  rw [← h.eq, List.length_append]

/-- The buffer was too small. -/
theorem Out.short (c : Ctx W src M) {F E d out rest} {s s' : St} (h : Out arch W src M F E d out rest s) (hm : s'.m = s.m) (hs : W.dhi - W.dlo ≤ F.length) :
    At arch W (Post W src M) .L_short_buf s' := by
  refine _root_.Lz4.Fast.short c (by rw [hm]; exact h.f.keep) ?_
  have := h.seqs.size; have := h.seqs.le
  unfold Enc.bound; omega

section
variable {F : List Byte} {E d p : Nat}

abbrev LoopA (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (Q : St → Prop) (p : Nat) : Prop :=
  ∀ enc a s, Srch arch W src enc M a s → p < s.si → ∀ z, Copy W z → At arch W Q (loop z) s

/-- What a sequence's numbers satisfy. -/
structure Ends (W : World) (src : List Byte) (E p : Nat) : Prop where
  lo : 4 ≤ E
  hi : E + 9 ≤ src.length
  p : p < E

theorem mlen_done (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {s} {out} (h : Out arch W src M F E d out [] s) (ha : s.anc = E) :
    At arch W (Post W src M) .L_mlen_done s := by
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
  rw [List.append_nil] at eq; subst eq
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨e1, e2, e3⟩ := he
  have := c.shi'; have := c.shi; have := c.stop'
  zc
  all_goals
    uz; zs
    zj h1
    · exact done (a := E) c (fx f) ⟨r10, ha, fits, bytes, seqs⟩ (Nat.le_of_eq si.symm) (by dz; omega) (by dz; omega) (by dz; rw [si]; exact t)
    z1; z1; z1; z1
    generalize hh : mul64 _ _ / 2 ^ 48 = k
    have hl : k < 65536 := hh ▸ hash_lt _ _
    zs
    have ht := fun z hz => t.put z hz (k := k) (v := s.si - 2) (by omega)
    rw [← si] at ht
    zj h2
    · have h2 := dx.symm.trans h2
      refine L out E _ ?_ ?_ true ⟨fun _ => h2, nofun⟩
      · exact ⟨fx f, ⟨r10, ha, fits, bytes, seqs⟩, Nat.le_of_eq si.symm, by dz; omega, ht true fun _ => h2⟩
      · dz; omega
    · have hu := c.ul (fun h => h2 (dx.trans h))
      zs
      refine .jmp (L out E _ ?_ ?_ false ⟨nofun, fun _ => hu⟩)
      · exact ⟨fx f, ⟨r10, ha, fits, bytes, seqs⟩, Nat.le_of_eq si.symm, by dz; omega, ht false nofun⟩
      · dz; omega

theorem mlen_last (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {s out} (h : Out arch W src M F E d out [b s.r8] s) (ha : s.anc = E) :
    At arch W (Post W src M) .L_mlen_last s := by
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have hl := h.le; simp only [List.length_singleton] at hl
  zc
  all_goals
    uz; zs
    zj h1
    · exact h.short c rfl (by omega)
    zs
    exact .jmp (mlen_done c L he (h.one (by omega) ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl) ha)

theorem mlen_loop (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) (n : Nat) : ∀ {s out}, Out arch W src M F E d out (tail s.r8) s →
    s.anc = E → 255 ≤ s.r8 → s.r8 < n → s.r8 < W64 → At arch W (Post W src M) .L_mlen_loop s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s out h ha h8 hn hw
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have hl := h.le; rw [tail_len] at hl
  rw [tail_ge h8] at h
  zc
  all_goals
    uz; zs
    zj h1
    · exact h.short c rfl (by omega)
    zs
    have O := fun {s'} => h.one (s' := s') (by omega)
    zj h3
    · exact ih (n - 255) (by omega) (O ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl) ha (Nat.le_of_not_lt h3) (by dz; omega) (by dz; omega)
    · rw [tail_lt (by omega)] at O
      exact .jmp (mlen_last c L he (O ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl) ha)

theorem mlen_loop8 (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) (n : Nat) : ∀ {s out}, Out arch W src M F E d out (tail s.r8) s →
    s.anc = E → 2040 ≤ s.r8 → s.r8 < n → s.r8 < W64 → s.di = lim arch s - s.r10 → s.r9 = 18446744073709551615 →
    At arch W (Post W src M) .L_mlen_loop8 s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s out h ha h8 hn hw hd h9
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have hl := h.le; rw [tail_len] at hl
  rw [tail_8 h8] at h
  zc
  all_goals
    uz; zs
    zj h1
    · exact h.short c rfl (by omega)
    zs
    have P := fun {s'} => h.push (s' := s') (l := List.replicate 8 (b 255))
    have O : ∀ i, i < out.length → put s.m s.r10 8 (byteOf s.r9) (W.dlo + i) = s.m (W.dlo + i) := fun i hi => put_out (by omega)
    have N : ∀ j, j < (List.replicate 8 (b 255)).length → put s.m s.r10 8 (byteOf s.r9) (W.dlo + out.length + j) = (List.replicate 8 (b 255)).getD j 0 := by
      intro j hj
      rw [List.length_replicate] at hj
      rw [put_in (by omega) (by omega), h9, byteOf_ones (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
    have K := f.keep; have K2 := f.put (x := s.r10) (w := 8) (v := byteOf s.r9) (by omega) (by omega)
    zj h3
    · exact ih (n - 2040) (by omega) (P (fk f, K2) rfl rfl rfl lz rfl rfl (by simp; omega) O N) ha (Nat.le_of_not_lt h3) (by dz; omega) (by dz; omega) (by dz; omega) h9
    zs
    zj h4
    · rw [tail_lt h4] at P
      exact mlen_last c L he (P (fk f, K2) rfl rfl rfl lz rfl rfl (by simp; omega) O N) ha
    · exact .jmp (mlen_loop c L he W64 (P (fk f, K2) rfl rfl rfl lz rfl rfl (by simp; omega) O N) ha (by dz; omega) (by dz; omega) (by dz; omega))

theorem mlen_long (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {s out} (h : Out arch W src M F E d out (ext s.r8) s)
    (ha : s.anc = E) (h8 : 15 ≤ s.r8) (hw : s.r8 < W64) : At arch W (Post W src M) .L_mlen_long s := by
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'
  rw [ext_ge h8] at h
  zc
  all_goals
    uz; zs
    zj h1
    · rw [tail_lt h1] at h
      have ⟨_, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
      exact mlen_last c L he ⟨fx f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ ha
    zs
    zj h2
    · exact mlen_loop c L he W64 ⟨fx f, seqs, off, si, r10, r12, fits, bytes, t, h.eq⟩ ha (by dz; omega) (by dz; omega) (by dz; omega)
    · zs
      exact .jmp (mlen_loop8 c L he W64 ⟨fx f, seqs, off, si, r10, r12, fits, bytes, t, h.eq⟩ ha (by dz; omega) (by dz; omega) (by dz; omega) rfl rfl)

theorem lit_done (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {s out} (h : Out arch W src M F E d out (rest d s.r8) s)
    (hw : s.r8 < W64) : At arch W (Post W src M) .L_copy_lit_done s := by
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have hl := h.le; simp only [rest, List.length_cons] at hl
  have h' : Out arch W src M F E d out ([b (d % 256), b (d / 256)] ++ ext s.r8) s := h
  have P := fun {s'} => h'.push (s' := s')
  have O : ∀ i, i < out.length → put s.m s.r10 2 (byteOf s.off) (W.dlo + i) = s.m (W.dlo + i) := fun i hi => put_out (by omega)
  have N : ∀ j, j < [b (d % 256), b (d / 256)].length → put s.m s.r10 2 (byteOf s.off) (W.dlo + out.length + j) = [b (d % 256), b (d / 256)].getD j 0 := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rw [put_in (by omega) (by omega), off, show W.dlo + out.length + j - s.r10 = j by omega]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with h | h <;> subst h
    · apply BitVec.eq_of_toNat_eq; simp [byteOf, b]
    · simp [byteOf, b]
  zc
  all_goals
    uz; zs
    zj h1
    · exact h.short c rfl (by dz; omega)
    have K2 := f.put (x := s.r10) (w := 2) (v := byteOf s.off) (by omega) (by omega)
    zs
    zj h3
    · exact mlen_long c L he (P (fk f, K2) rfl rfl rfl lz rfl rfl (by simp; omega) O N) si (Nat.le_of_not_lt h3) hw
    · rw [ext_lt h3] at P
      exact .jmp (mlen_done c L he (P (fk f, K2) rfl rfl rfl lz rfl rfl (by simp; omega) O N) si)

/-- In a copy: `i` literals are written after `T`, and how many are left. -/
structure Cp (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (F : List Byte) (E d : Nat) (T : List Byte) (a i m8 : Nat) (s : St) : Prop where
  o : Out arch W src M F E d (T ++ piece src a i) (piece src (a + i) (left arch s) ++ rest d s.r8) s
  len : a + i + left arch s ≤ src.length
  room : s.r10 + left arch s ≤ W.dhi
  r8 : s.r8 = m8
  w : s.r8 < W64

theorem Cp.f' {F E d T a i m8 s} (h : Cp arch W src M F E d T a i m8 s) : Fix arch W src M s := h.o.f
/-- `k` more are written. -/
theorem Cp.push {T a i m8 k} {s s' : St} (h : Cp arch W src M F E d T a i m8 s) (hk : k ≤ left arch s) (f : Fix arch W src M s') (o : s'.off = s.off) (e : s'.si = s.si)
    (r : s'.r10 = s.r10 + k) (r2 : lim arch s' = lim arch s) (t : s'.t = s.t) (u : s'.u = s.u) (h8 : s'.r8 = s.r8)
    (old : ∀ x, x < s.r10 → W.dlo ≤ x → s'.m x = s.m x) (new : ∀ j, j < k → s'.m (s.r10 + j) = src.getD (a + i + j) 0) :
    Out arch W src M F E d (T ++ piece src a (i + k)) (piece src (a + (i + k)) (left arch s - k) ++ rest d s'.r8) s' := by
  have g := h.o; have := h.room; have := h.len; have r10 := g.r10
  rw [show left arch s = k + (left arch s - k) by omega, piece_add, List.append_assoc] at g
  rw [piece_add, ← List.append_assoc, h8, ← Nat.add_assoc]
  refine g.push f o e (by rw [piece_len (by omega)]; exact r) r2 t u (by rw [piece_len (by omega)]; omega) (fun j hj => old _ (by omega) (by omega)) ?_
  intro j hj
  rw [piece_len (by omega)] at hj
  rw [piece_getD hj, ← new j hj, r10]

theorem byte_loop (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {T a m8} (n : Nat) : ∀ {s i}, Cp arch W src M F E d T a i m8 s →
    next1 arch s = W.slo + a + i → 1 ≤ left arch s → left arch s ≤ n → At arch W (Post W src M) .L_copy_lit_byte_loop s := by
  induction n with
  | zero => intro s i _ _ _ _; omega
  | succ n ih =>
  intro s i h di h1 hn
  have ⟨o, len, room, r8, w⟩ := h
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := o
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have := c.shi'; have := c.shi
  have K2 := f.put (x := s.r10) (w := 1) (v := byteOf (le s.m (next1 arch s) 1)) (by omega) (by omega)
  have O : ∀ x, x < s.r10 → W.dlo ≤ x → put s.m s.r10 1 (byteOf (le s.m (next1 arch s) 1)) x = s.m x := fun x hx _ => put_out (by omega)
  have N : ∀ j, j < 1 → put s.m s.r10 1 (byteOf (le s.m (next1 arch s) 1)) (s.r10 + j) = src.getD (a + i + j) 0 := by
    intro j hj
    rw [put_in (by omega) (by omega), show s.r10 + j - s.r10 = j by omega, byte_le _ _ hj, di, ← f.at_ c (by omega)]
    congr 1; omega
  have P := fun {s'} => h.push (s' := s') (k := 1) h1
  zc
  all_goals
    uz; zs
    zj h2
    · exact ih (i := i + 1) ⟨P (fk f, K2) rfl rfl rfl lz rfl rfl rfl O N, by dz; omega, by dz; omega, r8, w⟩ (by dz; omega) (by dz; omega) (by dz; omega)
    · rw [h2] at P
      exact .jmp (lit_done c L he (P (fk f, K2) rfl rfl rfl lz rfl rfl rfl O N) w)

theorem tail16 (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {T a m8} {s i} (h : Cp arch W src M F E d T a i m8 s) (di : s.di = W.slo + a + i)
    (h1 : 1 ≤ left arch s) (h2 : left arch s ≤ 16) (hi : 16 ≤ i) : At arch W (Post W src M) .L_copy_lit_tail16 s := by
  have ⟨o, len, room, r8, w⟩ := h
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := o
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have := c.shi'; have := c.shi
  rw [List.length_append, piece_len (by omega)] at r10 bytes
  have P := fun {s'} => h.push (s' := s') (k := left arch s) (Nat.le_refl _)
  rw [Nat.sub_self] at P
  have V : ∀ j, j < 16 → s.m (s.di + left arch s - 16 + j) = src.getD (a + i + left arch s + j - 16) 0 := by
    intro j hj; rw [← f.at_ c (by omega)]; congr 1; omega
  have K2 := f.put (x := s.r10 + left arch s - 16) (w := 16) (v := fun j => s.m (s.di + left arch s - 16 + j)) (by omega) (by omega)
  have O : ∀ x, x < s.r10 → W.dlo ≤ x → put s.m (s.r10 + left arch s - 16) 16 (fun j => s.m (s.di + left arch s - 16 + j)) x = s.m x := by
    intro x hx hx'
    by_cases l : x < s.r10 + left arch s - 16
    · exact put_out (by omega)
    · rw [put_in (by omega) (by omega), V _ (by omega)]
      have := bytes (x - W.dlo) (by omega)
      rw [show W.dlo + (x - W.dlo) = x by omega] at this
      rw [this, getD_app, ite_eq_right (by omega), piece_getD (by omega)]; congr 1; omega
  have N : ∀ j, j < left arch s → put s.m (s.r10 + left arch s - 16) 16 (fun j => s.m (s.di + left arch s - 16 + j)) (s.r10 + j) = src.getD (a + i + j) 0 := by
    intro j hj
    rw [put_in (by omega) (by omega), V _ (by omega)]; congr 1; omega
  zc
  all_goals
    uz; zs
    exact .jmp (lit_done c L he (P (fk f, K2) rfl rfl rfl lz rfl rfl rfl O N) w)

/-- Bytes of `src` in a vector register, stored where they go. -/
theorem N16 (c : Ctx W src M) {s} (f : Fix arch W src M s) {x y i j : Nat} {m : Nat → Byte} (hx : x = W.slo + i) (hi : i + 16 ≤ src.length) (hj : j < 16) :
    put m y 16 (fun j => s.m (x + j)) (y + j) = src.getD (i + j) 0 := by
  rw [put_in (by omega) (by omega), hx, ← f.at_ c (by omega)]; congr 1; omega

theorem loop32c (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {T a m8} (n : Nat) : ∀ {s i}, Cp arch W src M F E d T a i m8 s →
    s.di = W.slo + a + i → 33 ≤ left arch s → left arch s ≤ n → At arch W (Post W src M) .L_copy_lit_loop32 s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s i h di h1 hn
  have ⟨o, len, room, r8, w⟩ := h
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := o
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have := c.shi'; have := c.shi
  generalize hm : put (put s.m s.r10 16 fun j => s.m (s.di + j)) (s.r10 + 16) 16 (fun j => s.m (s.di + 16 + j)) = m'
  have O : ∀ x, x < s.r10 → W.dlo ≤ x → m' x = s.m x := fun x hx _ => by rw [← hm, put_out (by omega), put_out (by omega)]
  have N : ∀ j, j < 32 → m' (s.r10 + j) = src.getD (a + i + j) 0 := by
    intro j hj; rw [← hm]
    by_cases l : j < 16
    · rw [put_out (by omega)]; exact N16 c f (by omega) (by omega) l
    · rw [show s.r10 + j = s.r10 + 16 + (j - 16) by omega, N16 c f (i := a + i + 16) (by omega) (by omega) (by omega)]; congr 1; omega
  have K2 : ∀ x, ¬ (W.dlo ≤ x ∧ x < W.dhi) → m' x = M x := fun x hx => by
    rw [← hm, put_out (by omega), put_out (by omega)]; exact keep x hx
  have C : ∀ {s'}, Fix arch W src M s' → s'.off = s.off → s'.si = s.si → s'.r10 = s.r10 + 32 → lim arch s' = lim arch s → s'.t = s.t → s'.u = s.u → s'.r8 = s.r8 →
      s'.m = m' → left arch s' = left arch s - 32 → Cp arch W src M F E d T a (i + 32) m8 s' := by
    intro s' a1 a2 a3 a4 a5 a6 a7 a8 a9 a11
    exact ⟨by rw [a11]; exact h.push (k := 32) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 (by rw [a9]; exact O) (by rw [a9]; exact N), by omega, by omega, by omega, by omega⟩
  zc
  all_goals
    uz; zs
    rw [hm]
    zj h2
    · exact ih (n - 32) (by omega) (i := i + 32) (C (s' := _) (fk f, K2) rfl rfl rfl lz rfl rfl rfl rfl lz) (by dz; omega) (by dz; omega) (by dz; omega)
    zs
    zj h3
    · exact tail16 c L he (C (fk f, K2) rfl rfl rfl lz rfl rfl rfl rfl lz) (by dz; omega) (by dz; omega) (by dz; omega) (by omega)
    have h4 := C (s' := { s with r10 := s.r10 + 32, m := m', di := s.di + 32, r9 := s.r9 - 32, ll := s.ll - 32 }) (fk f, K2) rfl rfl rfl lz rfl rfl rfl rfl lz
    zs
    refine .jmp (tail16 c L he (i := i + 32 + 16) (m8 := m8) (T := T) (a := a) ⟨h4.push (k := 16) (by dz; omega) (fk h4.f', ?_) rfl rfl rfl lz rfl rfl rfl ?_ ?_,
      by dz; omega, by dz; omega, r8, w⟩ (by dz; omega) (by dz; omega) (by dz; omega) (by omega))
    · exact h4.f'.put (x := s.r10 + 32) (w := 16) (v := fun j => m' (s.di + 32 + j)) (by omega) (by omega)
    · intro x hx _; dsimp only at hx ⊢; exact put_out (by omega)
    · intro j hj; exact N16 c h4.f' (by dz; omega) (by omega) hj

theorem big (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {T a m8} {s} (h : ∀ {s'}, Fix arch W src M s' → s'.m = s.m → s'.off = s.off →
      s'.si = s.si → s'.r8 = s.r8 → left arch s' = left arch s → s'.r10 = s.r10 → lim arch s' = lim arch s → s'.t = s.t → s'.u = s.u → Cp arch W src M F E d T a 0 m8 s')
    (f : Fix arch W src M s) (ha : s.anc = a) (h1 : 17 ≤ left arch s) (hl : a + left arch s ≤ src.length) (room : s.r10 + left arch s ≤ W.dhi) (h10 : W.dlo ≤ s.r10) :
    At arch W (Post W src M) .L_copy_lit_big s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have := c.shi'; have := c.shi
  have C := h (s' := s) f rfl rfl rfl rfl lz rfl lz rfl rfl
  have P := fun {s'} => C.push (s' := s') (k := left arch s) (Nat.le_refl _)
  rw [Nat.sub_self] at P
  have N : left arch s ≤ 32 → ∀ j, j < left arch s → put (put s.m s.r10 16 fun j => s.m (s.ax + s.anc + j)) (s.r10 + left arch s - 16) 16
      (fun j => s.m (s.ax + s.anc + left arch s - 16 + j)) (s.r10 + j) = src.getD (a + 0 + j) 0 := by
    intro h2 j hj
    by_cases l : left arch s ≤ j + 16
    · rw [show s.r10 + j = s.r10 + left arch s - 16 + (j + 16 - left arch s) by omega, N16 c f (i := a + left arch s - 16) (by omega) (by omega) (by omega)]; congr 1; omega
    · rw [put_out (by omega)]; exact N16 c f (by omega) (by omega) (by omega)
  zc
  all_goals
    uz; zs
    zj h2
    · uz
      exact .jmp (loop32c c L he W64 (h (fx f) rfl rfl rfl rfl lz rfl lz rfl rfl) (by dz; rw [ax, ha]; rfl) (by dz; omega) (by dz; omega))
    zs
    refine .jmp (lit_done c L he (P (fk f, ?_) rfl rfl rfl lz rfl rfl rfl ?_ ?_) C.w)
    · intro x hx; dsimp only; rw [put_out (by omega), put_out (by omega)]; exact keep x hx
    · intro x hx _; dsimp only; rw [put_out (by omega), put_out (by omega)]
    · intro j hj
      dsimp only
      exact N (by omega) j hj

theorem copy_literals (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {T a m8} {s} (h : ∀ {s'}, Fix arch W src M s' → s'.m = s.m → s'.off = s.off →
      s'.si = s.si → s'.r8 = s.r8 → left arch s' = left arch s → s'.r10 = s.r10 → lim arch s' = lim arch s → s'.t = s.t → s'.u = s.u →
      Out arch W src M F E d T (piece src a (left arch s) ++ rest d s'.r8) s')
    (f : Fix arch W src M s) (ha : s.anc = a) (hl : a + left arch s + 12 ≤ src.length) (h8 : s.r8 = m8) (w : s.r8 < W64) :
    At arch W (Post W src M) .L_copy_literals s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have := c.dhi'; have := c.shi'; have := c.shi
  have H := h (s' := s) f rfl rfl rfl rfl lz rfl lz rfl rfl
  have r10 := H.r10; have r12 := H.r12; have fits := H.fits
  have le := H.le; rw [List.length_append, piece_len (by omega)] at le
  have C : left arch s ≤ lim arch s - s.r10 → ∀ {s'}, Fix arch W src M s' → s'.m = s.m → s'.off = s.off →
      s'.si = s.si → s'.r8 = s.r8 → left arch s' = left arch s → s'.r10 = s.r10 → lim arch s' = lim arch s → s'.t = s.t → s'.u = s.u → Cp arch W src M F E d T a 0 m8 s' := by
    intro h2 s' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have o := h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    rw [← a6] at o
    rw [← List.append_nil T] at o
    exact ⟨o, by omega, by omega, by omega, by omega⟩
  have S : left arch s ≤ lim arch s - s.r10 → left arch s ≠ 0 → ∀ {s'}, Fix arch W src M s' → s'.anc = s.anc → s'.m = s.m → s'.off = s.off →
      s'.si = s.si → s'.r8 = s.r8 → left arch s' = left arch s → s'.r10 = s.r10 → lim arch s' = lim arch s → s'.t = s.t → s'.u = s.u →
      At arch W (Post W src M) .L_copy_lit_small_tight s' := by
    intro h2 h1 s' a1 a0 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have := a1.ax
    have B := fun {s''} => byte_loop c L he (F := F) (d := d) (T := T) (a := a) (m8 := m8) (left arch s) (s := s'') (i := 0)
    have C := fun {s'} => C h2 (s' := s')
    zc
    all_goals
      uz; zs
      exact .jmp (B (C (fx a1) a2 a3 a4 a5 a6 a7 a8 a9 a10) (by dz; omega) (by dz; omega) (by dz; omega))
  zc
  all_goals
    uz; zs
    zj h1
    · have G := fun {s'} => h (s' := s')
      rw [h1] at G
      exact lit_done c L he (G (fx f) rfl rfl rfl rfl h1 rfl lz rfl rfl) w
    zs
    zj h2
    · exact H.short c rfl (by dz; omega)
    have C := fun {s'} => C (by omega) (s' := s'); have S := fun {s'} => S (by omega) h1 (s' := s')
    zs
    zj h3
    · exact big c L he (s := { s with di := _, zf := _, cf := _, lt := _ }) C (fx f) ha (by dz; omega) (by dz; omega) (by dz; omega) (by dz; omega)
    zs
    zj h4
    · exact S (fx f) rfl rfl rfl rfl rfl lz rfl lz rfl rfl
    zs
    zj h5
    · exact S (fx f) rfl rfl rfl rfl rfl lz rfl lz rfl rfl
    zs
    have C := C (s' := s) f rfl rfl rfl rfl lz rfl lz rfl rfl
    have P := fun {s'} => C.push (s' := s') (Nat.le_refl _)
    rw [Nat.sub_self] at P
    refine .jmp (lit_done c L he (P (fk f, f.put (x := s.r10) (w := 16) (v := fun j => s.m (s.ax + s.anc + j)) (by omega) (by omega)) rfl rfl rfl lz rfl rfl rfl ?_ ?_) C.w)
    · intro x hx _; dsimp only at hx ⊢; exact put_out (by omega)
    · intro j hj; dsimp only [left] at hj ⊢; exact N16 c f (by omega) (by omega) (by omega)

/-- The same bytes, seen from a later state. -/
theorem Out.re {F E d out r} {s s' : St} (h : Out arch W src M F E d out r s) (f : Fix arch W src M s') (hm : s'.m = s.m) (o : s'.off = s.off) (i : s'.si = s.si)
    (r1 : s'.r10 = s.r10) (r2 : lim arch s' = lim arch s) (t : s'.t = s.t) (u : s'.u = s.u) : Out arch W src M F E d out r s' :=
  ⟨f, h.seqs, o.trans h.off, i.trans h.si, r1.trans h.r10, r2.trans h.r12, h.fits, by rw [hm]; exact h.bytes, by rw [t, u]; exact h.t, h.eq⟩

/-- The literals come after `x`. -/
structure Li (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (F : List Byte) (E d a : Nat) (out x : List Byte) (s : St) : Prop where
  o : Out arch W src M F E d out (x ++ (piece src a (left arch s) ++ rest d s.r8)) s
  anc : s.anc = a
  hl : a + left arch s + 12 ≤ src.length
  w : s.r8 < W64

theorem Li.go (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {a out} {s} (h : Li arch W src M F E d a out [] s) :
    At arch W (Post W src M) .L_copy_literals s :=
  copy_literals c L he (T := out) (a := a) (m8 := s.r8) (fun f a1 a2 a3 a4 a5 a6 a7 a8 a9 => by rw [a4]; exact h.o.re f a1 a2 a3 a6 a7 a8 a9) h.o.f h.anc h.hl rfl h.w

theorem lit_len_last (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {a out} {s} (h : Li arch W src M F E d a out [b s.di] s) :
    At arch W (Post W src M) .L_lit_len_last s := by
  have ⟨o, anc, hl, w⟩ := h
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := o
  have := c.dhi'; have le := o.le; simp only [List.length_append, List.length_singleton] at le
  zc
  all_goals
    uz; zs
    zj h1
    · exact o.short c rfl (by omega)
    zs
    exact .jmp (Li.go c L he (a := a) (out := out ++ [b s.di]) ⟨o.one (by omega) ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl, anc, hl, w⟩)

theorem lit_len_loop (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {a} (n : Nat) : ∀ {s out}, Li arch W src M F E d a out (tail s.di) s →
    255 ≤ s.di → s.di < n → s.di < W64 → At arch W (Post W src M) .L_lit_len_loop s := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s out h h8 hn hw
  have ⟨o, anc, hl, w⟩ := h
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := o
  have := c.dhi'; have le := o.le; simp only [List.length_append, tail_len] at le
  rw [tail_ge h8, List.cons_append] at o
  zc
  all_goals
    uz; zs
    zj h1
    · exact o.short c rfl (by omega)
    zs
    have O := fun {s'} => o.one (s' := s') (by omega)
    zj h3
    · exact ih (n - 255) (by omega) (out := out ++ [b 255]) ⟨O ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl, anc, hl, w⟩ (Nat.le_of_not_lt h3) (by dz; omega) (by dz; omega)
    · rw [tail_lt (by omega)] at O
      exact .jmp (lit_len_last c L he (a := a) (out := out ++ [b 255]) ⟨O ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl, anc, hl, w⟩)

theorem lit_len_long (c : Ctx W src M) (L : LoopA arch W src M (Post W src M) p) (he : Ends W src E p) {a out} {s} (hd : s.di < 16)
    (h : Li arch W src M F E d a out (b (15 * 16 + s.di) :: tail (left arch s - 15)) s) (h9 : 15 ≤ left arch s) (hr : s.r10 < W.dhi) :
    At arch W (Post W src M) .L_lit_len_long s := by
  have ⟨o, anc, hl, w⟩ := h
  have ⟨f, seqs, off, si, r10, r12, fits, bytes, t, eq⟩ := o
  have := c.dhi'; have := c.shi'; have := c.shi
  rw [List.cons_append] at o
  zc
  all_goals
    uz; z1; rw [or_240 hd]; zs
    have O := fun {s'} => o.one (s' := s') (by omega)
    zj h1
    · rw [tail_lt h1] at O
      exact lit_len_last c L he (a := a) ⟨O ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl, anc, hl, w⟩
    · exact .jmp (lit_len_loop c L he (a := a) W64 ⟨O ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) rfl rfl rfl lz rfl rfl, anc, hl, w⟩ (Nat.le_of_not_lt h1) (by dz; omega) (by dz; omega))
end

theorem fwd_done (c : Ctx W src M) {p} (L : LoopA arch W src M (Post W src M) p) {enc a d q s} (h : Ext arch W src enc M a p d q s) :
    At arch W (Post W src M) .L_fwd_done s := by
  have ⟨f, e, aq, dq, d1, d2, q12, di, ll, mb, lo, hi, pp, eqs, t⟩ := h
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'; have := c.dhi'
  have he : Ends W src s.si p := ⟨by omega, by omega, pp⟩
  have S := Enc.Seqs.snoc seqs aq (m := s.si - q) (by omega) d1 d2 dq eqs q12 (by omega)
  rw [show q + (s.si - q) = s.si by omega] at S
  have hp : (piece src a (q - a)).length = q - a := piece_len (by omega)
  have B : ∀ {s'}, Fix arch W src M s' → s'.m = s.m → s'.off = d → s'.si = s.si → s'.r10 = s.ptr → lim arch s' = W.dhi → s'.t = s.t → s'.u = s.u →
      Out arch W src M (enc ++ encSeq (piece src a (q - a)) d (s.si - q)) s.si d enc (encSeq (piece src a (q - a)) d (s.si - q)) s' :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 => ⟨a1, S, a3, a4, a5.trans ptr, a6, fits, by rw [a2]; exact bytes, by rw [a7, a8]; exact t, rfl⟩
  generalize enc ++ encSeq (piece src a (q - a)) d (s.si - q) = F at B
  unfold encSeq at B; rw [hp] at B
  have hn : (if (!(decide (s.si - s.mb < 15) || decide (s.si - s.mb = 15))) = true then 15 else s.si - s.mb) = nib (s.si - s.mb) := by
    unfold nib; simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; split <;> omega
  have hb := Fmt.nib_le (s.si - s.mb)
  have R : s.si - q - 4 = s.si - s.mb := by omega
  rw [R] at B
  zc
  all_goals
    uz; zs
    zj h1
    · have o := B (s' := { s with off := d, r10 := s.ptr, r12 := W.dhi }) (fx f) rfl rfl rfl rfl (by first | exact rfl | exact end_) rfl rfl
      exact o.short c rfl (by rw [← o.eq, List.length_append]; omega)
    first
      | z1; z1; z1; z1; refine step rfl ?_; dsimp only [next, holds, St.set, St.get, Option.bind, Option.map]; rw [hn]
      | z1; z1; z1; refine step rfl ?_; dsimp only [next, holds, St.set, St.get, Option.bind, Option.map]; rw [hn]
    zs
    have e9 : s.ptr < W.dhi := by omega
    zj h2
    · rw [show nib (q - a) = 15 by unfold nib; omega, ext_ge (by omega)] at B
      exact lit_len_long c L he (a := a) (out := enc) (by dz; omega)
        ⟨by dz; rw [ll]; exact B (fx f) rfl di rfl rfl end_ rfl rfl, anc, by dz; omega, by dz; omega⟩ (by dz; omega) e9
    · rw [show nib (q - a) = q - a by unfold nib; omega, ext_lt (by omega)] at B
      z1; rw [shl4 (by omega)]; z1; rw [or_16 (by omega)]; zs
      rw [show s.ll * 16 / 2 ^ 4 = s.ll by omega]
      have o := B (s' := { s with off := d, r10 := s.ptr, r12 := W.dhi }) (fx f) rfl rfl rfl rfl (by first | exact rfl | exact end_) rfl rfl
      refine .jmp (Li.go c L he (F := F) (d := d) (a := a) (out := enc ++ [b ((q - a) * 16 + nib (s.si - s.mb))]) ⟨?_, anc, by dz; omega, by dz; omega⟩)
      dz; rw [ll]; try rw [di]
      exact o.one (by dz; omega) ⟨_, rfl, byteOf0 _⟩ (fun k => fk f, k) (by first | exact rfl | exact di) rfl rfl (by first | exact rfl | exact end_) rfl rfl
end Lz4.Fast
