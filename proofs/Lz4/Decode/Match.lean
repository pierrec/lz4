import Lz4.Decode.Short
namespace Lz4.Decode
variable {arch : Arch}
variable {W : World} {D off n : Nat} {M : Nat → Byte} {Q : St → Prop}

/-! ## Periods of 1, 2, 4 and 8 bytes -/

/-- A value of `w` bytes repeated over 8 bytes. -/
theorem rep1 {v j : Nat} (h : v < 256) (hj : j < 8) : byteOf (mul64 v x0101010101010101) j = byteOf v 0 := by
  apply byteOf_eq
  rw [mul64, x0101010101010101, Nat.mod_eq_of_lt (show v * 72340172838076673 < W64 by omega)]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMod]
  · have : v * 72340172838076673 / 1 = v * 72340172838076673 := by omega
    omega
  · have : v * 72340172838076673 / 256 = v * 282578800148737 := by omega
    omega
  · have : v * 72340172838076673 / 65536 = v * 1103823438081 := by omega
    omega
  · have : v * 72340172838076673 / 16777216 = v * 4311810305 := by omega
    omega
  · have : v * 72340172838076673 / 4294967296 = v * 16843009 := by omega
    omega
  · have : v * 72340172838076673 / 1099511627776 = v * 65793 := by omega
    omega
  · have : v * 72340172838076673 / 281474976710656 = v * 257 := by omega
    omega
  · have : v * 72340172838076673 / 72057594037927936 = v * 1 := by omega
    omega
theorem rep2 {v j : Nat} (h : v < 65536) (hj : j < 8) : byteOf (mul64 v x1000100010001) j = byteOf v (j % 2) := by
  apply byteOf_eq
  rw [mul64, x1000100010001, Nat.mod_eq_of_lt (show v * 281479271743489 < W64 by omega)]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMod]
  · have : v * 281479271743489 / 1 = v * 281479271743489 := by omega
    omega
  · have : v * 281479271743489 / 1 = v * 281479271743489 := by omega
    have : v * 281479271743489 / 256 = v * 281479271743489 / 256 := by omega
    have : v * 281479271743489 / 256 = v / 256 + v * 1099528405248 := by
      rw [show v * 281479271743489 = v + 256 * (v * 1099528405248) by omega, Nat.add_mul_div_left _ _ (by decide)]
    omega
  · have : v * 281479271743489 / 65536 = v * 4295032833 := by omega
    omega
  · have : v * 281479271743489 / 65536 = v * 4295032833 := by omega
    have : v * 281479271743489 / 16777216 = v * 4295032833 / 256 := by omega
    have : v * 4295032833 / 256 = v / 256 + v * 16777472 := by
      rw [show v * 4295032833 = v + 256 * (v * 16777472) by omega, Nat.add_mul_div_left _ _ (by decide)]
    omega
  · have : v * 281479271743489 / 4294967296 = v * 65537 := by omega
    omega
  · have : v * 281479271743489 / 4294967296 = v * 65537 := by omega
    have : v * 281479271743489 / 1099511627776 = v * 65537 / 256 := by omega
    have : v * 65537 / 256 = v / 256 + v * 256 := by
      rw [show v * 65537 = v + 256 * (v * 256) by omega, Nat.add_mul_div_left _ _ (by decide)]
    omega
  · have : v * 281479271743489 / 281474976710656 = v * 1 := by omega
    omega
  · have : v * 281479271743489 / 281474976710656 = v * 1 := by omega
    have : v * 281479271743489 / 72057594037927936 = v * 1 / 256 := by omega
    have : v * 1 / 256 = v / 256 + v * 0 := by
      rw [show v * 1 = v + 256 * (v * 0) by omega, Nat.add_mul_div_left _ _ (by decide)]
    omega
theorem rep4 {v j : Nat} (h : v < 4294967296) (hj : j < 8) :
    byteOf (v ||| shl64 v 32) j = byteOf v (j % 4) := by
  have e : v ||| shl64 v 32 = v + v * 4294967296 := by
    rw [shl64, show 32 % 64 = 32 from rfl, Nat.shiftLeft_eq, show 2 ^ 32 = 4294967296 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.or_comm, show v * 4294967296 = v <<< 32 by rw [Nat.shiftLeft_eq], ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    omega
  rw [e]; apply byteOf_eq
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceMod]
  · have : (v + v * 4294967296) / 1 = v / 1 + v * 4294967296 := by omega
    omega
  · have : (v + v * 4294967296) / 256 = v / 256 + v * 16777216 := by omega
    omega
  · have : (v + v * 4294967296) / 65536 = v / 65536 + v * 65536 := by omega
    omega
  · have : (v + v * 4294967296) / 16777216 = v / 16777216 + v * 256 := by omega
    omega
  · have : (v + v * 4294967296) / 4294967296 = v := by omega
    have : (v + v * 4294967296) / 4294967296 = v / 1 := by omega
    omega
  · have : (v + v * 4294967296) / 4294967296 = v := by omega
    have : (v + v * 4294967296) / 1099511627776 = v / 256 := by omega
    omega
  · have : (v + v * 4294967296) / 4294967296 = v := by omega
    have : (v + v * 4294967296) / 281474976710656 = v / 65536 := by omega
    omega
  · have : (v + v * 4294967296) / 4294967296 = v := by omega
    have : (v + v * 4294967296) / 72057594037927936 = v / 16777216 := by omega
    omega

/-- `off` bytes loaded from the start of the match source, as the `j`th byte of the output. -/
theorem src_byte (cx : Cx W D off n) {m : Nat → Byte} (hA : Agree M D off m D) {a w j k : Nat} (ha : a + off = D)
    (hj : j < w) (hw : w ≤ off) (hk : Mul off k) (e : a + j + k = D + k') : byteOf (le m a w) j = spec M D off (D + k') := by
  rw [byte_le _ _ hj, hA _ (by omega)]; exact spec_per cx.off0 hk (by omega) e.symm

theorem mulSplat (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D = s.ax)
    (hA : Agree M D off s.m s.ax) (h7 : D < T) (h8 : Mul off 8)
    (hv : ∀ j, j < 8 → byteOf (mul64 s.di s.r12) j = spec M D off (D + j)) :
    Runs (machine W.env) (copy arch) Q [.i (.mul .di .di .r12), .jmp .L_splat] s := by
  obtain ⟨cx, e13, e10, tl, rm⟩ := w
  z1; exact .jmp (splat hq _ T wcx hD hA h7 h8 hv)

theorem wild (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D = s.ax)
    (hA : Agree M D off s.m s.ax) (h3 : s.r11 + off = s.ax) (h7 : D < T) : Copies arch W Q .L_wild s := by
  have hA' : Agree M D off s.m D := hD ▸ hA
  cases arch <;> (
  open_w; zs; zj h
  · exact noSplat hq _ T wcx hD hA h3 h7
  zs; zj h1
  · exact noSplat hq _ T wcx hD hA h3 h7
  have hp : off = 1 ∨ off = 2 ∨ off = 4 ∨ off = 8 := by
    have : off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 ∨ off = 8 := by omega
    rw [e10] at h1
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;> simp at h1 ⊢
  zs; zj h2
  · uz; zs; zj h4
    · uz; zs
      refine .jmp (splat hq _ T wcx hD hA h7 (Mul.one.of_eq (by omega)) fun j hj => ?_)
      exact src_byte cx hA' (by omega) hj (by omega) Mul.one (by omega)
    · have o4 : off = 4 := by omega
      uz; zs
      refine .jmp (splat hq _ T wcx hD hA h7 ⟨2, by omega⟩ fun j hj => ?_)
      dsimp only; rw [rep4 (le_lt _ _ 4) hj]
      exact src_byte cx hA' (by omega) (by omega) (by omega) (k := off * (j / 4 + 1)) ⟨j / 4 + 1, Nat.mul_comm ..⟩ (by subst o4; omega)
  zj h4
  · have o2 : off = 2 := by omega
    uz; z1; z1; refine mulSplat hq _ T wcx hD hA h7 ⟨4, by omega⟩ fun j hj => ?_
    refine (rep2 (le_lt _ _ 2) hj).trans ?_
    exact src_byte cx hA' (by omega) (by omega) (by omega) (k := off * (j / 2 + 1)) ⟨j / 2 + 1, Nat.mul_comm ..⟩ (by subst o2; omega)
  · have o1 : off = 1 := by omega
    z1; z1; refine mulSplat hq _ T wcx hD hA h7 ⟨8, by omega⟩ fun j hj => ?_
    refine (rep1 (le_lt _ _ 1) hj).trans ?_
    exact src_byte cx hA' (by omega) (by omega) (by omega) (k := off * (j + 1)) ⟨j + 1, Nat.mul_comm ..⟩ (by subst o1; omega))

/-! ## Copies with no room to spare -/

theorem bytes_ (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hD : D ≤ s.ax) (hA : Agree M D off s.m s.ax)
    (h3 : s.r11 + off = s.ax) (h1 : s.ax + s.r14 = D + n) (h2 : 0 < s.r14) : Copies arch W Q .L_bytes s := by
  have hk : Mul off off := Mul.one
  generalize hj : s.r14 = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zs; zj h
  · refine ih _ ?_ _ ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> try omega
    bytes hk
  · refine .jmp (.ret (hq _ ?_ ?_)) <;> (try dsimp only)
    · omega
    · bytes hk)

theorem bit {x k : Nat} (h : x < 16) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) : k &&& x = 0 ↔ x % (2 * k) < k := by
  have : ∀ x < 16, ∀ k ∈ [1, 2, 4, 8], (k &&& x = 0 ↔ x % (2 * k) < k) := by decide
  exact this x h k (by simpa using hk)

/-- What holds between the last few loads and stores: `s.r14 % k` bytes are left. -/
structure Tail (W : World) (D off n : Nat) (M : Nat → Byte) (s : St) (k : Nat) : Prop where
  cx : Cx W D off n
  o16 : 16 ≤ off
  d : D ≤ s.ax
  a : Agree M D off s.m s.ax
  r : s.r11 + off = s.ax
  n16 : s.r14 < 16
  left : s.ax + s.r14 % k = D + n

set_option hygiene false in
macro "tail" l:term : tactic => `(tactic|
  (obtain ⟨cx, o16, hD, hA, h3, hn, hl⟩ := t
   have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx
   have hk : Mul off off := Mul.one
   cases arch <;> (
   uz; zs; zj h <;> rw [bit hn (by omega)] at h
   · exact $l hq _ ⟨cx, o16, hD, hA, h3, hn, by (try dsimp only); omega⟩
   · zs
     refine .jmp ($l hq _ ⟨cx, o16, ?_, ?_, ?_, hn, ?_⟩) <;> (try dsimp only) <;> try omega
     bytes hk)))

theorem exact160 (hq : Lands D off n M Q) (s : St) (t : Tail W D off n M s 1) : Copies arch W Q .L_exact160 s := by
  have h : s.ax = D + n := by have := t.left; omega
  cases arch <;> (
  uz; exact .jmp (.ret (hq _ h (h ▸ t.a))))
theorem exact161 (hq : Lands D off n M Q) (s : St) (t : Tail W D off n M s 2) : Copies arch W Q .L_exact161 s := by
  tail exact160
theorem exact162 (hq : Lands D off n M Q) (s : St) (t : Tail W D off n M s 4) : Copies arch W Q .L_exact162 s := by
  tail exact161
theorem exact164 (hq : Lands D off n M Q) (s : St) (t : Tail W D off n M s 8) : Copies arch W Q .L_exact164 s := by
  tail exact162
theorem exact168 (hq : Lands D off n M Q) (s : St) (t : Tail W D off n M s 16) : Copies arch W Q .L_exact168 s := by
  tail exact164

theorem exact16 (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hD : D ≤ s.ax) (hA : Agree M D off s.m s.ax)
    (h3 : s.r11 + off = s.ax) (h1 : s.ax + s.r14 = D + n) (h2 : 16 ≤ off) : Copies arch W Q .L_exact16 s := by
  have hk : Mul off off := Mul.one
  generalize hj : s.r14 = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zs; zj h
  · exact exact168 hq _ ⟨cx, h2, hD, hA, h3, h, by (try dsimp only); omega⟩
  · zs
    refine .jmp (ih _ ?_ _ ?_ ?_ ?_ ?_ rfl) <;> (try dsimp only) <;> try omega
    bytes hk)

theorem exact_ (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hD : D = s.ax) (hA : Agree M D off s.m s.ax)
    (h3 : s.r11 + off = s.ax) (h1 : s.r14 = n) (h2 : s.r10 = off) : Copies arch W Q .L_exact s := by
  have n0 := cx.n0
  cases arch <;> (
  uz; zs; zj h
  · refine exact16 hq _ cx ?_ hA h3 ?_ ?_ <;> (try dsimp only) <;> omega
  · refine .jmp (bytes_ hq _ cx ?_ hA h3 ?_ ?_) <;> (try dsimp only) <;> omega)

/-! ## The entry -/

theorem matchLoop (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hD : D ≤ s.ax) (hA : Agree M D off s.m s.ax)
    (h3 : s.r11 + off = s.ax) (h1 : s.r12 + 32 = D + n) (h2 : 32 ≤ off) (h4 : s.ax < s.r12 + 1) (h5 : s.di + off = s.r12) :
    Copies arch W Q .L_matchLoop s := by
  have hk : Mul off off := Mul.one
  generalize hj : D + n - s.ax = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  have ⟨o0, _, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zm; cut (s.ax + 32), hk
  zs; zj h
  · refine ih _ ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ rfl <;> (try dsimp only) <;> first | omega | bytes0
  · zs
    refine .jmp (.ret (hq _ ?_ ?_)) <;> (try dsimp only)
    · omega
    · bytes hk)

theorem matchOther (hq : Lands D off n M Q) (s : St) (cx : Cx W D off n) (hD : D = s.ax) (hA : Agree M D off s.m s.ax)
    (h3 : s.r11 + off = s.ax) (h1 : s.r14 = n) (h2 : s.r10 = off) (h4 : s.ax + s.r12 = W.hi) :
    Copies arch W Q .L_matchOther s := by
  have ⟨o0, n0, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zs; zj h
  · refine wild hq _ (D + n) ⟨cx, ?_, h2, ?_, ?_⟩ hD hA h3 ?_ <;> (try dsimp only) <;> omega
  zs; zj h'
  · exact exact_ hq _ cx hD hA h3 h1 h2
  · zs
    refine .jmp (wild hq _ (D + n - 32) ⟨cx, ?_, h2, ?_, ?_⟩ hD hA h3 ?_) <;> (try dsimp only) <;> omega)

/-- **The match copy.** From `copyMatch`, with the match's distance in `r10`,
its length in `r14`, `ax` where it goes, `r11` where it comes from and `r12`
the room from `ax` to the end of dst, the code reaches `next` having loaded and
stored only inside dst, whatever the CPU's features. There `ax` is just past
the match, and every byte before it is what LZ4 says. -/
theorem copyMatch (s : St) (cx : Cx W D off n) (hD : s.ax = D) (h3 : s.r11 + off = s.ax) (h1 : s.r14 = n)
    (h2 : s.r10 = off) (h4 : s.ax + s.r12 = W.hi) :
    Copies arch W (fun s' => s'.ax = D + n ∧ ∀ i, i < D + n → s'.m i = spec s.m D off i) .L_copyMatch s := by
  have hA : Agree s.m D off s.m s.ax := by
    intro i hi; unfold spec; rw [dite_eq_right (by omega)]
  have hq : Lands D off n s.m (fun s' => s'.ax = D + n ∧ ∀ i, i < D + n → s'.m i = spec s.m D off i) :=
    fun _ a b => ⟨a, b⟩
  have ⟨o0, n0, lo, hi', top, bot, og'⟩ := cx
  cases arch <;> (
  uz; zs; zj h
  · exact matchOther hq _ cx hD.symm hA h3 h1 h2 h4
  zs; zj h'
  · exact matchOther hq _ cx hD.symm hA h3 h1 h2 h4
  zs; zj h5
  · exact matchOther hq _ cx hD.symm hA h3 h1 h2 h4
  zs
  refine .jmp (matchLoop hq _ cx ?_ hA h3 ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> omega)

end Lz4.Decode
