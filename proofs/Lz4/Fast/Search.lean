import Lz4.Fast.Lemmas
/-! The search loop, up to a match or the end. -/
namespace Lz4.Fast
set_option maxHeartbeats 400000

/-- What the loop keeps, and memory outside `dst`. -/
structure Fix (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (s : St) : Prop where
  ax : s.ax = W.slo
  cx : s.cx = W.tab
  dx : s.dx = W.use
  r11 : s.r11 = 0
  one : One arch s
  end_ : s.end_ = W.dhi
  sn : s.sn + 14 = src.length
  stop : s.stop = W.stop
  keep : ∀ a, ¬ (W.dlo ≤ a ∧ a < W.dhi) → s.m a = M a

/-- `enc` is written, and stands for the first `a` bytes of `src`. -/
structure Enc (W : World) (src enc : List Byte) (a : Nat) (s : St) : Prop where
  ptr : s.ptr = W.dlo + enc.length
  anc : s.anc = a
  fits : W.dlo + enc.length ≤ W.dhi
  bytes : ∀ i, i < enc.length → s.m (W.dlo + i) = enc.getD i 0
  seqs : Enc.Seqs src 0 enc a

def Post (W : World) (src : List Byte) (M : Nat → Byte) (t : St) : Prop :=
  (∀ a, ¬ (W.dlo ≤ a ∧ a < W.dhi) → t.m a = M a) ∧
  ((t.o1 = 18446744073709551615 ∧ W.dhi - W.dlo < Enc.bound src.length) ∨
   ∃ enc, Enc.Seqs src 0 enc t.o2 ∧ t.o1 = enc.length ∧ W.dlo + enc.length ≤ W.dhi ∧ t.o2 ≤ t.o0 ∧ W.stop ≤ t.o0 ∧ t.o0 ≤ 2 * src.length ∧
     (∀ i, i < enc.length → t.m (W.dlo + i) = enc.getD i 0) ∧ Tab (W.use = 0) t.t t.u t.o0)

set_option hygiene false in
macro "fx" h:term : term => `(⟨by first | exact ($h).ax | rfl, ($h).cx, ($h).dx, by first | exact ($h).r11 | rfl, by first | exact True.intro | (dsimp only [One]; done) | (dsimp only [One]; exact ($h).one), ($h).end_, ($h).sn, ($h).stop, ($h).keep⟩)
set_option hygiene false in
macro "fk" h:term "," k:term : term => `(⟨by first | exact ($h).ax | rfl, ($h).cx, ($h).dx, by first | exact ($h).r11 | rfl, by first | exact True.intro | (dsimp only [One]; done) | (dsimp only [One]; exact ($h).one), ($h).end_, ($h).sn, ($h).stop, $k⟩)
set_option hygiene false in
macro "en" h:term : term => `(⟨($h).ptr, ($h).anc, ($h).fits, ($h).bytes, ($h).seqs⟩)

variable {arch : Arch} {W : World} {src : List Byte} {M : Nat → Byte} {Q : St → Prop}

theorem Fix.at_ (c : Ctx W src M) {s} (h : Fix arch W src M s) {i} (hi : i < src.length) : s.m (W.slo + i) = src.getD i 0 := by
  rw [h.keep _ (c.apart _ (by omega) (by have := c.shi; omega)), c.smem i hi]
/-- Equal words are equal bytes. -/
theorem Fix.eqs (c : Ctx W src M) {s} (h : Fix arch W src M s) {p off n} (hp : p + n ≤ src.length) (ho : off ≤ p)
    (e : ∀ j, j < n → s.m (W.slo + p + j) = s.m (W.slo + (p - off) + j)) : Eqs src p off n := by
  intro i hi
  have := e i hi
  rw [Nat.add_assoc, Nat.add_assoc, h.at_ c (by omega), h.at_ c (by omega)] at this
  rw [this]; congr 1; omega

theorem done (c : Ctx W src M) {s enc a} (f : Fix arch W src M s) (e : Enc W src enc a s) (h1 : a ≤ s.si) (h2 : W.stop ≤ s.si) (h3 : s.si ≤ 2 * src.length)
    (t : Tab (W.use = 0) s.t s.u s.si) : At arch W (Post W src M) .L_done s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.dhi'
  zc
  all_goals
    uz; zs
    exact .ret ⟨keep, .inr ⟨enc, by dz; rw [anc]; exact seqs, by dz; omega, fits, by dz; omega, h2, h3, bytes, t⟩⟩

theorem short (c : Ctx W src M) {s} (k : ∀ a, ¬ (W.dlo ≤ a ∧ a < W.dhi) → s.m a = M a) (h : W.dhi - W.dlo < Enc.bound src.length) :
    At arch W (Post W src M) .L_short_buf s := by
  zc <;> (uz; zs; exact .ret ⟨k, .inl ⟨rfl, h⟩⟩)

/-- A search step at `p`: the state where a match of 4 bytes is found. -/
structure Found (arch : Arch) (W : World) (src enc : List Byte) (M : Nat → Byte) (a p : Nat) (s : St) : Prop where
  f : Fix arch W src M s
  e : Enc W src enc a s
  lo : a ≤ s.si
  hi : s.si ≤ W.stop + 1
  p : p ≤ s.si
  o1 : 1 ≤ offs arch s
  o2 : offs arch s ≤ 65535
  o3 : offs arch s ≤ s.si
  eqs : Eqs src s.si (offs arch s) 4
  t : Tab (W.use = 0) s.t s.u (s.si + 2)

/-- At `loop`. -/
structure Srch (arch : Arch) (W : World) (src enc : List Byte) (M : Nat → Byte) (a : Nat) (s : St) : Prop where
  f : Fix arch W src M s
  e : Enc W src enc a s
  lo : a ≤ s.si
  hi : s.si < W.stop
  t : Tab (W.use = 0) s.t s.u s.si

/-- The same 4 bytes. -/
theorem Fix.four (c : Ctx W src M) {s} (h : Fix arch W src M s) {p d n v} (hp : p + 4 ≤ src.length) (hd : d ≤ p) (hv : v = le s.m (W.slo + p) (4 + n))
    (e : v % 4294967296 = le s.m (s.ax + (p - d)) 4) : Eqs src p d 4 := by
  refine h.eqs c hp hd (le_eq ?_)
  rw [h.ax] at e
  rw [← e, hv]; exact (le_trunc s.m _ (k := 4)).symm

section
variable {enc : List Byte} {a p : Nat} {z : Bool}
/-- `L`: going on with the search is right, from any later position. -/
abbrev LoopK (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (Q : St → Prop) (enc : List Byte) (a p : Nat) (z : Bool) : Prop :=
  ∀ s, Srch arch W src enc M a s → p < s.si → At arch W Q (loop z) s
abbrev FoundK (arch : Arch) (W : World) (src : List Byte) (M : Nat → Byte) (Q : St → Prop) (enc : List Byte) (a p : Nat) : Prop :=
  ∀ s, Found arch W src enc M a p s → At arch W Q .L_match_found s

theorem no_match (c : Ctx W src M) (y : Copy W z) (L : LoopK arch W src M (Post W src M) enc a p z) {s} (f : Fix arch W src M s) (e : Enc W src enc a s) (h1 : a ≤ s.si) (h2 : s.si < W.stop)
    (hp : p ≤ s.si) (h9 : s.r9 = s.si + 2) (t : Tab (W.use = 0) s.t s.u (s.si + 2)) : At arch W (Post W src M) (miss z) s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have nz := y.nil; have hu := y.ul
  zc2
  all_goals
    try replace hu := hu rfl
    uz; zs; zj h
    · exact L _ ⟨fx f, en e, by dz; omega, by dz; omega, t.mono (by dz; omega)⟩ (by dz; omega)
    · exact .jmp (done c (fx f) (en e) (by dz; omega) (by dz; omega) (by dz; omega) (t.mono (by dz; omega)))

theorem try3 (c : Ctx W src M) (y : Copy W z) (L : LoopK arch W src M (Post W src M) enc a p z) (K : FoundK arch W src M (Post W src M) enc a p)
    {s} (f : Fix arch W src M s) (e : Enc W src enc a s) (h1 : a ≤ s.si) (h2 : s.si < W.stop)
    (hp : p ≤ s.si) (h8 : s.r8 = le s.m (W.slo + s.si + 1) 7) (t : Tab (W.use = 0) s.t s.u (s.si + 1)) :
    At arch W (Post W src M) (match3 z) s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have h8' : s.r8 / 2 ^ 8 = le s.m (W.slo + s.si + 2) 6 := by rw [h8]; exact le_shift s.m (W.slo + s.si + 1) (k := 1) (n := 6)
  have nz := y.nil; have hu := y.ul
  zc2
  all_goals
    try replace hu := hu rfl
    uz; z1; rw [h8']; z1; z1; z1
    generalize hh : mul64 _ _ / 2 ^ 48 = h3
    have hl : h3 < 65536 := hh ▸ hash_lt _ _
    zs
    have hg := t.ent _ nz hl
    have ht := (t.mono (Nat.le_add_right _ 1)).put _ nz (k := h3) (v := s.si + 2) (Nat.le_refl _)
    dsimp only [entu, updu] at hg ht
    first
      | have := nz rfl; generalize s.t h3 = r at *
      | rw [r11]; generalize ent (s.u (h3 / 2 ^ 5)) h3 (s.t h3) 0 = r at *
    have ⟨d1, d2⟩ := dist (q := s.si + 2) (r := r) (by omega) (by omega)
    generalize Int.toNat ((((s.si + 2 : Nat) : Int) - (r : Int)) % 18446744073709551616) &&& 65535 = d at *
    zj h
    · exact no_match c y L (fx f) (en e) h1 h2 hp rfl ht
    zs
    zj h'
    · uz; zs
      refine .jmp (K _ ⟨fx f, en e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> dz <;> try omega
      · exact f.four c (n := 2) (by omega) d1 rfl h'
      · exact ht.mono (by omega)
    · exact .jmp (no_match c y L (fx f) (en e) h1 h2 hp rfl ht)

theorem try2 (c : Ctx W src M) (y : Copy W z) (L : LoopK arch W src M (Post W src M) enc a p z) (K : FoundK arch W src M (Post W src M) enc a p)
    {s} (f : Fix arch W src M s) (e : Enc W src enc a s) (h1 : a ≤ s.si) (h2 : s.si < W.stop)
    (hp : p ≤ s.si) (h8 : s.r8 = le s.m (W.slo + s.si) 8) (h12 : s.r12 = s.si + 1) (h10 : s.r10 ≤ s.si + 1) (t : Tab (W.use = 0) s.t s.u (s.si + 1)) :
    At arch W (Post W src M) (match2 z) s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have h8' : s.r8 / 2 ^ 8 = le s.m (W.slo + s.si + 1) 7 := by rw [h8]; exact le_shift s.m (W.slo + s.si) (k := 1) (n := 7)
  have nz := y.nil; have hu := y.ul
  zc2
  all_goals
    try replace hu := hu rfl
    uz; z1; rw [h8']; z1; rw [h12]; zs
    have d1 : s.si + 1 - s.r10 &&& 65535 ≤ s.si + 1 := by rw [and_ffff]; omega
    have d2 : s.si + 1 - s.r10 &&& 65535 ≤ 65535 := by rw [and_ffff]; omega
    generalize s.si + 1 - s.r10 &&& 65535 = d at *
    zj h
    · exact try3 c y L K (fx f) (en e) h1 h2 hp rfl t
    zs
    zj h'
    · uz; zs
      refine .jmp (K _ ⟨fx f, en e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> dz <;> try omega
      · exact f.four c (n := 3) (by omega) d1 rfl h'
      · exact t.mono (by omega)
    · exact .jmp (try3 c y L K (fx f) (en e) h1 h2 hp rfl t)

theorem loop1 (c : Ctx W src M) (y : Copy W z) (L : LoopK arch W src M (Post W src M) enc a p z) (K : FoundK arch W src M (Post W src M) enc a p)
    {s} (f : Fix arch W src M s) (e : Enc W src enc a s) (h1 : a ≤ s.si) (h2 : s.si < W.stop)
    (hp : p ≤ s.si) (t : Tab (W.use = 0) s.t s.u s.si) :
    At arch W (Post W src M) (loop z) s := by
  have ⟨ax, cx, dx, r11, one, end_, sn, stop, keep⟩ := f
  have ⟨ptr, anc, fits, bytes, seqs⟩ := e
  have := c.shi'; have := c.shi; have := c.stop'
  have nz := y.nil; have hu := y.ul
  zc2
  all_goals
    try replace hu := hu rfl
    uz; z1; z1; z1; z1
    generalize hh : mul64 _ _ / 2 ^ 48 = k1
    have l1 : k1 < 65536 := hh ▸ hash_lt _ _
    z1; z1; z1; z1
    generalize hh2 : mul64 _ _ / 2 ^ 48 = k2
    have l2 : k2 < 65536 := hh2 ▸ hash_lt _ _
    zs
    have g1 := t.ent _ nz l1
    have g4 := Nat.le_trans (t.two _ nz l1 l2) (Nat.le_add_right _ 1)
    have t2 := ((t.put _ nz (k := k1) (v := s.si) (Nat.le_refl _)).mono (Nat.le_add_right _ 1)).put _ nz (k := k2) (v := s.si + 1) (Nat.le_refl _)
    dsimp only [entu, updu, ent2] at g1 g4 t2
    first
      | have := nz rfl; generalize s.t k1 = r at *
      | rw [r11]; generalize ent (s.u (k1 / 2 ^ 5)) k1 (s.t k1) 0 = r at *
    have ⟨d1, d2⟩ := dist (q := s.si) (r := r) (by omega) (by omega)
    generalize Int.toNat ((((s.si : Nat) : Int) - (r : Int)) % 18446744073709551616) &&& 65535 = d at *
    zj h
    · exact try2 c y L K (fx f) (en e) h1 h2 hp (by dz; rw [ax]) rfl g4 t2
    zs
    zj h'
    · refine K _ ⟨fx f, en e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dz <;> try omega
      · exact f.four c (n := 4) (v := le s.m (s.ax + s.si) 8) (by omega) d1 (by rw [ax]) h'
      · exact t2.mono (by omega)
    · exact .jmp (try2 c y L K (fx f) (en e) h1 h2 hp (by dz; rw [ax]) rfl g4 t2)
end
end Lz4.Fast
