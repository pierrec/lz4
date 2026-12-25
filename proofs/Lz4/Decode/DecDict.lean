import Lz4.Decode.DecCopy
/-! The part of a match that is in `dict`. -/
namespace Lz4.Decode.Dec
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {Q : St → Prop} {s0 : St} {D a c : Nat}

/-- `k` bytes of the copy done, and what `dictDone` needs of the registers. -/
structure DI (s0 : St) (D a k : Nat) (t : St) : Prop where
  cx : t.cx = s0.cx
  dx : t.dx = s0.dx
  bx : t.bx = s0.bx
  r8 : t.r8 = s0.r8
  r9 : t.r9 = s0.r9
  si : t.si = s0.si
  r10 : t.r10 = s0.r10
  ax : t.ax = D + k
  m : Cpd s0.m t.m D a k

def DQ (arch : Arch) (W : World) (Q : St → Prop) (s0 : St) (D a c : Nat) : Prop :=
  ∀ t : St, DI s0 D a c t → At arch W Q .L_dictDone t

theorem dictShort0 (hq : DQ arch W Q s0 D a c) {s : St} (h : DI s0 D a c s) : At arch W Q .L_dictShort0 s := by
  cases arch <;> (
  uz; exact .jmp (hq _ h))

theorem dictShort1 (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} {k} (h : DI s0 D a k s) (h1 : s.r11 = a + k)
    (h2 : k + s.r14 % 2 = c) : At arch W Q .L_dictShort1 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and1] at h3
  · have : k = c := by omega
    subst this; exact dictShort0 hq ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩
  · zs; refine .jmp (dictShort0 hq ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, ?_⟩)
    cpd m)

theorem dictShort2 (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} {k} (h : DI s0 D a k s) (h1 : s.r11 = a + k)
    (h2 : k + s.r14 % 4 = c) : At arch W Q .L_dictShort2 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and2] at h3
  · exact dictShort1 A hq (k := k) ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 (by dsimp only; omega)
  · zs; refine .jmp (dictShort1 A hq (k := k + 2) ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega))
    cpd m)

theorem dictShort4 (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} {k} (h : DI s0 D a k s) (h1 : s.r11 = a + k)
    (h2 : k + s.r14 % 8 = c) : At arch W Q .L_dictShort4 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and4] at h3
  · exact dictShort2 A hq (k := k) ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 (by dsimp only; omega)
  · zs; refine .jmp (dictShort2 A hq (k := k + 4) ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega))
    cpd m)

theorem dictShort8 (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} {k} (h : DI s0 D a k s) (h1 : s.r11 = a + k)
    (h2 : k + s.r14 = c) (h4 : s.r14 < 16) : At arch W Q .L_dictShort8 s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3 <;> rw [and8] at h3
  · exact dictShort4 A hq (k := k) ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 (by dsimp only; omega)
  · zs; refine .jmp (dictShort4 A hq (k := k + 8) ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega))
    cpd m)

theorem dictShort (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} {k} (h : DI s0 D a k s) (h1 : s.r11 = a + k)
    (h2 : k + s.r14 = c) : At arch W Q .L_dictShort s := by
  generalize hj : s.r14 = j at h2
  induction j using Nat.strongRecOn generalizing s k with
  | _ j ih =>
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3
  · exact dictShort8 A hq (k := k) ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 (by dsimp only; omega) h3
  · zs; refine .jmp (ih (j - 16) (by omega) (k := k + 16) ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, ?_⟩
      (by dsimp only; omega) (by dsimp only; omega) (by omega))
    cpd m)

theorem dictLoop (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} {k} (h : DI s0 D a k s) (h1 : s.r11 = a + k)
    (h2 : s.r12 + 32 = D + c) (h3 : s.di + 32 = a + c) (h4 : k + 32 ≤ c) : At arch W Q .L_dictLoop s := by
  generalize hj : c - k = j
  induction j using Nat.strongRecOn generalizing s k with
  | _ j ih =>
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zm
  have m2 : Cpd s0.m (put (put s.m s.ax 16 fun j => s.m (s.r11 + j)) (s.ax + 16) 16
      fun j => s.m (s.r11 + 16 + j)) D a (k + 32) := by cpd m
  revert m2
  generalize (put (put s.m s.ax 16 fun j => s.m (s.r11 + j)) (s.ax + 16) 16
      fun j => s.m (s.r11 + 16 + j)) = m'
  intro m2
  zs; zj h5
  · refine ih (c - (k + 32)) (by omega) (k := k + 32) ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, m2⟩
      (by dsimp only; omega) h2 h3 (by omega) rfl
  · zs; refine .jmp (hq _ ⟨cx, dx, bx, r8, r9, si, r10, by dsimp only; omega, ?_⟩)
    cpd m2)

theorem dictCall (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} (h : DI s0 D a 0 s) (h1 : s.r11 = a)
    (h2 : s.r14 = c) : At arch W Q .L_dictCall s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs
  refine .call ⟨rfl, by dsimp only [World.env, InD]; omega, by dsimp only [World.env, Rd, InD]; omega⟩ fun t ht => ?_
  have ⟨tm, t0, t1, t2, t3, t4, t5, t6, t7⟩ := ht
  zs
  refine .jmp (hq _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  all_goals (try (simp only [t0, t1, t2, t3, t4, t5, t6, t7]; omega))
  dsimp only at tm ⊢; rw [tm]
  cpd m)

theorem dictCopy (A : Cp W D a c) (hq : DQ arch W Q s0 D a c) {s : St} (h : DI s0 D a 0 s) (h1 : s.r11 = a)
    (h2 : s.r14 = c) : At arch W Q .L_dictCopy s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ := h
  cases arch <;> (
  uz; zs; zj h3
  · exact dictShort A hq (k := 0) ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 (by dsimp only; omega)
  zs; zj h4
  · exact dictCall A hq ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 h2
  · zs; refine .jmp (dictLoop A hq (k := 0) ⟨cx, dx, bx, r8, r9, si, r10, ax, m⟩ h1 ?_ ?_ ?_) <;> (try dsimp only) <;> omega)

/-- After `w` bytes from `dict`, of which `c` are of a match. -/
theorem Dyn.dicted {dict out : List Byte} {t u : St} {off w : Nat} (h : Dyn W M out t) (B : Bufs W) (dl : W.klo + dict.length = W.khi)
    (hd : ∀ i, i < dict.length → M (W.klo + i) = dict.getD i 0) (e0 : W.lo = W.org) (hlt : out.length < off) (hc : c ≤ off - out.length)
    (ho : off - out.length ≤ dict.length) (hw : c ≤ w) (hf : t.ax + w ≤ W.hi) (um : Cpd t.m u.m t.ax (W.khi - (off - out.length)) w)
    (ucx : u.cx = t.cx) (udx : u.dx = t.dx) (ubx : u.bx = t.bx) (ur8 : u.r8 = t.r8) (ur9 : u.r9 = t.r9) (uax : u.ax = t.ax + c) :
    Dyn W M (Block.copyMatch dict off c out) u := by
  have ax := h.ax; have apK := B.apartK; have keep := h.keep
  refine h.app (c := c) (cm_length ..) (by omega) ucx udx ubx ur8 ur9 uax (fun i hi => cm_lt _ _ hi) ?_ ?_ ?_
  · intro i h1 h2; rw [um, ite_eq_right (by omega)]
  · intro i hi
    rw [um, ite_eq_left (by omega), cm_ge _ _ (by omega) (by omega) (by omega) (by omega), ite_eq_left (by omega),
      keep _ (apK _ (by omega) (by omega)), ← hd _ (by omega)]
    congr 1; omega
  · intro x hx; rw [um, ite_eq_right (by omega)]

/-- The rest of the match, `q` bytes, comes from the start of `dst`. -/
theorem dictDone {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop} (k : Cont arch W M dict N P)
    {out r off q} {u : St} (hd : Dyn W M (Block.copyMatch dict off c out) u) (hs : Src W M u.si r) (hr : r.length < N) (h10 : u.r10 = q)
    (hq : q ≠ 0 → c = off - out.length) (o0 : out.length < off) (hf : u.ax + q ≤ W.hi) :
    At arch W (P (some (r, Block.copyMatch dict off (c + q) out))) .L_dictDone u := by
  have hl : (Block.copyMatch dict off c out).length = out.length + c := cm_length ..
  have cx := hd.cx; have dx := hd.dx; have ax := hd.ax; have og := hd.og; have hi := hd.hi
  have top := k.bufs.dhi; have low := k.bufs.low; have lo := k.bufs.dst
  cases arch <;> (
  uz; zs; zj h2
  · rw [show q = 0 by omega]
    exact k.next _ _ _ hr (dy hd) hs
  · have := hq (by omega)
    zs
    refine .jmp (copyMatch_in (D := u.ax) (off := off) (n := q) _ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rfl ?_ ?_ ?_ ?_ fun v hax hm hsame => ?_)
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · rw [cm_add]
      refine k.next _ _ _ hr (hd.matched (n := q) (by omega) (by omega) (by omega) hsame.cx hsame.dx hsame.bx hsame.r8 hsame.r9
        hax hm fun a ha => hsame.m a (by omega)) ?_
      show Src W M v.si r
      rw [hsame.si]; exact hs)

set_option maxHeartbeats 1000000 in
theorem dictOk {dict : List Byte} {N : Nat} {P : Option (List Byte × List Byte) → St → Prop} (k : Cont arch W M dict N P) :
    DictOk arch W M dict N P := by
  intro s out r n off h hs hr h14 h10 ho h11 hlt hfit
  have ⟨cx, dx, r8, bx, r9, ax, og, hi, keep, bytes⟩ := h
  have ⟨b0, b1, b2, b3, b4, b5, b6, b7, apS, apK, hist⟩ := k.bufs
  have dl := k.dlen
  obtain ⟨z, hz⟩ : ∃ z, z = arch := ⟨_, rfl⟩
  cases arch <;> (
  uz; zs; zj h1
  · rw [afterLen, ite_eq_left (by omega), k.none_]; exact corrupt keep
  zs; zj h0
  · have := k.bufs.none (by omega) (by omega)
    rw [afterLen, ite_eq_left (by omega), k.none_]; exact corrupt keep
  have e0 := k.bufs.some (by omega)
  rw [afterLen, ite_eq_right (by omega)]
  -- `c` bytes are in `dict`, and `q` more follow from the start of `dst`.
  have go : ∀ (c q : Nat) (t : St), c ≤ off - out.length → c + q = n + 4 → 0 < c → (q ≠ 0 → c = off - out.length) →
      Dyn W M out t → t.si = s.si → t.r10 = q → t.r11 = W.khi - (off - out.length) → t.r14 = c →
      At z W (P (some (r, Block.copyMatch dict off (n + 4) out))) .L_dictCopy t := by
    subst hz
    intro c q t hc hcq c0 hq0 ht tsi t10 t11 t14
    have ⟨tcx, tdx, tr8, tbx, tr9, tax, tog, thi, tkeep, tbytes⟩ := ht
    have A : Cp W t.ax (W.khi - (off - out.length)) c :=
      ⟨by omega, by omega, .inr (by omega), apart_of (fun x h1 h2 => apK x (by omega) (by omega)) (by omega) (by omega), by omega, by omega⟩
    refine dictCopy (s0 := t) A ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Cpd.zero⟩ t11 t14
    intro u hu
    have ⟨ucx, udx, ubx, ur8, ur9, usi, u10, uax, um⟩ := hu
    rw [← hcq]
    exact dictDone k (ht.dicted k.bufs dl k.dict e0 (by omega) hc (by omega) (Nat.le_refl _) (by omega) um ucx udx ubx ur8 ur9 uax) (by rw [usi, tsi]; exact hs) hr (by omega) hq0 (by omega) (by omega)
  subst hz; zs; zj h2
  · refine go (n + 4) 0 _ ?_ ?_ ?_ ?_ (dy h) rfl rfl ?_ h14 <;> (try dsimp only) <;> omega
  · zs; refine .jmp (go (off - out.length) (n + 4 - (off - out.length)) _ ?_ ?_ ?_ ?_ (dy h) rfl ?_ ?_ ?_) <;> (try dsimp only) <;> omega)
#print axioms dictOk
end Lz4.Decode.Dec
