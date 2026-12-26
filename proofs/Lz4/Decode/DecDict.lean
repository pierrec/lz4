import Lz4.Decode.DecCopy
/-! The part of a match that is in `dict`. -/
namespace Lz4.Decode.Dec
variable {arch : Arch}
variable {W : World} {M : Nat → Byte} {Q : St → Prop} {s0 : St} {D a c : Nat}

theorem dictCopy (A : Cp W D a c) (hq : Cq arch W Q true s0 D a c) {s : St} (h : Ci true s0 D a 0 s) (h1 : s.r11 = a)
    (h2 : s.r14 = c) : At arch W Q .L_dictCopy s := by
  have ⟨lo, hi, fr, ap, tp, tp'⟩ := A; have ax := h.ax
  cases arch <;> (
  uz; zs; zj h3
  · exact copy16 A hq (k := 0) { h with } h1 (by dsimp only; omega)
  zs; zj h4
  · exact copyCall A hq { h with } h1 h2
  · zs; refine .jmp (copyLoop A hq (k := 0) { h with } h1 ?_ ?_ ?_ nofun) <;> (try dsimp only [cond]) <;> omega)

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
    refine dictCopy (s0 := t) A ?_ ⟨rfl, rfl, rfl, rfl, rfl, And.intro rfl rfl, rfl, Cpd.zero⟩ t11 t14
    intro u hu _
    have ⟨ucx, udx, ubx, ur8, ur9, ⟨usi, u10⟩, uax, um⟩ := hu
    rw [← hcq]
    exact dictDone k (ht.dicted k.bufs dl k.dict e0 (by omega) hc (by omega) (Nat.le_refl _) (by omega) um ucx udx ubx ur8 ur9 uax) (by rw [usi, tsi]; exact hs) hr (by omega) hq0 (by omega) (by omega)
  subst hz; zs; zj h2
  · refine go (n + 4) 0 _ ?_ ?_ ?_ ?_ (dy h) rfl rfl ?_ h14 <;> (try dsimp only) <;> omega
  · zs; refine .jmp (go (off - out.length) (n + 4 - (off - out.length)) _ ?_ ?_ ?_ ?_ (dy h) rfl ?_ ?_ ?_) <;> (try dsimp only) <;> omega)
end Lz4.Decode.Dec
