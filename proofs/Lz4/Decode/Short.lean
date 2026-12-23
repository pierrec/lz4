import Lz4.Decode.Copy
namespace Lz4.Decode
variable {arch : Arch}
variable {W : World} {D off n : Nat} {M : Nat → Byte} {Q : St → Prop}

/-- `x0` to `x3` hold the 64 bytes that belong at `b`. -/
structure Pat (D off : Nat) (M : Nat → Byte) (s : St) (b : Nat) : Prop where
  p0 : ∀ j, j < 16 → s.x0 j = spec M D off (b + j)
  p1 : ∀ j, j < 16 → s.x1 j = spec M D off (b + 16 + j)
  p2 : ∀ j, j < 16 → s.x2 j = spec M D off (b + 32 + j)
  p3 : ∀ j, j < 16 → s.x3 j = spec M D off (b + 48 + j)

set_option hygiene false in
/-- The bytes after storing a pattern `he` further on than where it belongs. -/
macro "pats" he:term : tactic => `(tactic|
  (intro i hi
   dsimp only [put] at hi ⊢
   repeat' split
   all_goals first
     | (exfalso; omega)
     | exact hA i (by omega)
     | (rw [hP.p0 _ (by omega)]; exact spec_per o0 $he (by omega) (by omega))
     | (rw [hP.p1 _ (by omega)]; exact spec_per o0 $he (by omega) (by omega))
     | (rw [hP.p2 _ (by omega)]; exact spec_per o0 $he (by omega) (by omega))
     | (rw [hP.p3 _ (by omega)]; exact spec_per o0 $he (by omega) (by omega))))

theorem tileEnd (hq : Lands D off n M Q) (s : St) (T b e : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hP : Pat D off M s b) (he : Mul off e) (h1 : b + e = s.ax) (h2 : D ≤ b + off)
    (h3 : T < s.ax + 32) : Copies arch W Q .L_tileEnd s := by
  cases arch <;> (
  open_w; zs; zj h
  · exact wildDone hq _ T w' (by bytes0)
  · zs
    refine .jmp (wildDone hq _ T w' ?_)
    pats he)

theorem tileCheck (hq : Lands D off n M Q) (s : St) (T b e : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hP : Pat D off M s b) (he : Mul off e) (h1 : b + e = s.ax) (h2 : D ≤ b + off)
    (h3 : s.r12 + 32 = T) (hd : Mul off s.di) (h4 : 0 < s.di) (h5 : s.di ≤ 64) (h6 : s.ax ≤ T + 32) :
    Copies arch W Q .L_tileCheck s := by
  generalize hj : T + 64 - s.ax = j
  induction j using Nat.strongRecOn generalizing s e with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · uz; zs
    refine .jmp (ih _ ?_ _ (e + s.di) w' ?_ ?_ ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ (he.add hd) ?_ ?_ hd ?_ ?_ ?_ rfl) <;>
      (try dsimp only) <;> try omega
    pats he
  · refine .jmp (tileEnd hq _ T b e w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ he h1 h2 ?_)
    (try dsimp only); omega)

theorem tileCheck48 (hq : Lands D off n M Q) (s : St) (T b e : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hP : Pat D off M s b) (he : Mul off e) (h1 : b + e = s.ax) (h2 : D ≤ b + off)
    (h3 : s.r12 + 32 = T) (hd : Mul off s.di) (h4 : s.di = 48) (h6 : s.ax ≤ T + 32) :
    Copies arch W Q .L_tileCheck48 s := by
  generalize hj : T + 64 - s.ax = j
  induction j using Nat.strongRecOn generalizing s e with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · uz; zs
    refine .jmp (ih _ ?_ _ (e + s.di) w' ?_ ?_ ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ (he.add hd) ?_ ?_ hd ?_ ?_ rfl) <;>
      (try dsimp only) <;> try omega
    pats he
  · refine .jmp (tileEnd hq _ T b e w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ he h1 h2 ?_)
    (try dsimp only); omega)

theorem tile (hq : Lands D off n M Q) (s : St) (T b e : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hP : Pat D off M s b) (he : Mul off e) (h1 : b + e = s.ax) (h2 : D ≤ b + off)
    (hd : Mul off s.di) (h4 : 0 < s.di) (h5 : s.di ≤ 64) (h6 : s.ax ≤ T + 32) (h7 : D < T) :
    Copies arch W Q .L_tile s := by
  cases arch <;> (
  open_w; zs; zj h
  · refine tileCheck48 hq _ T b e w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ he h1 h2 ?_ hd h h6
    (try dsimp only); omega
  · refine .jmp (tileCheck hq _ T b e w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ he h1 h2 ?_ hd h4 h5 h6)
    (try dsimp only); omega)

theorem tileStep (hq : Lands D off n M Q) (s : St) (T b e : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (hP : Pat D off M s b) (he : Mul off e) (h1 : b + e = s.ax) (h2 : D ≤ b + off)
    (hd : Mul off s.di) (h4 : 0 < s.di) (h5 : s.di ≤ 64) (h6 : s.ax ≤ T + 32) (h7 : D < T)
    (hr : Mul off s.r14) (h8 : 0 < s.r14) (h9 : s.r14 ≤ 64) : Copies arch W Q .L_tileStep s := by
  generalize hj : 64 - s.di = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · exact tile hq _ T b e w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ he h1 h2 hd h4 h5 h6 h7
  · zs; zj h'
    · exact tile hq _ T b e w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ he h1 h2 hd h4 h5 h6 h7
    · zs
      refine .jmp (ih _ ?_ _ w' hD hA ⟨hP.p0, hP.p1, hP.p2, hP.p3⟩ h1 (hd.add hr) ?_ ?_ h6 hr h8 h9 rfl) <;>
        (try dsimp only) <;> omega)

set_option maxHeartbeats 2000000 in
theorem double16 (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (h0 : s.ax ≤ T) (hk : Mul off s.di) (h1 : 16 ≤ s.di) (h2 : s.di < 32)
    (h3 : s.r11 + s.di = s.ax) (h4 : D ≤ s.r11 + off) (hr : Mul off s.r14) (h8 : 0 < s.r14) (h9 : s.r14 ≤ 64)
    (h7 : D < T) : Copies arch W Q .L_double16 s := by
  cases arch <;> (
  open_w; zm; cut (s.ax + 16), hk
  zm; cut (s.ax + s.di), hk
  zs; zj h
  · exact wildDone hq _ T w' (by bytes0)
  have hk2 : Mul off (s.di + s.di) := hk.add hk
  zs; zj h'
  · omega
  zs; zj h'
  · refine farLoop hq _ T _ w' ?_ ?_ ?_ hk2 ?_ ?_ h4 <;> (try dsimp only) <;> first | omega | bytes0
  zm; cut (s.ax + s.di + 32), hk2
  zm; cut (s.ax + s.di + s.di + s.di), hk2
  zs; zj h2
  · refine tileStep hq _ T s.r11 (s.di + s.di + (s.di + s.di)) w' ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ ((hk.add hk).add (hk.add hk)) ?_ h4 hk2
      ?_ ?_ ?_ h7 hr h8 h9 <;> (try dsimp only) <;> first
      | omega
      | bytes0
      | (intro j hj; rw [hA _ (by omega)] <;> (try (congr 1 <;> omega)))
  · z1
    refine .jmp (tile hq _ T s.r11 (s.di + s.di + (s.di + s.di)) w' ?_ ?_ ⟨?_, ?_, ?_, ?_⟩ ((hk.add hk).add (hk.add hk)) ?_ h4
      (hk2.add hk2) ?_ ?_ ?_ h7) <;> (try dsimp only) <;> first
      | omega
      | bytes0
      | (intro j hj; rw [hA _ (by omega)] <;> (try (congr 1 <;> omega))))

set_option maxHeartbeats 1000000 in
theorem doubleLoop (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (h0 : s.ax ≤ T) (hk : Mul off s.di) (h1 : 8 ≤ s.di) (h2 : s.di < 32)
    (h3 : s.r11 + s.di = s.ax) (h4 : D ≤ s.r11 + off) (hr : Mul off s.r14) (h8 : 0 < s.r14) (h9 : s.r14 ≤ 64)
    (h7 : D < T) : Copies arch W Q .L_doubleLoop s := by
  generalize hj : 32 - s.di = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · exact double16 hq _ T w' hD hA h0 hk (by (try dsimp only); omega) h2 h3 h4 hr h8 h9 h7
  have hk2 : Mul off (s.di + s.di) := hk.add hk
  zm; cut (s.ax + 8), hk
  zm; cut (s.ax + s.di), hk
  zs; zj h'
  · exact wildDone hq _ T w' (by bytes0)
  zs; zj h2
  · refine ih _ ?_ _ w' ?_ ?_ ?_ hk2 ?_ ?_ ?_ h4 hr h8 h9 rfl <;> (try dsimp only) <;> first | omega | bytes0
  · refine .jmp (double16 hq _ T w' ?_ ?_ ?_ hk2 ?_ ?_ ?_ h4 hr h8 h9 h7) <;> (try dsimp only) <;> first | omega | bytes0)

theorem double (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D ≤ s.ax)
    (hA : Agree M D off s.m s.ax) (h0 : s.ax ≤ T) (hk : Mul off s.di) (h1 : 8 ≤ s.di) (h2 : s.di < 32)
    (h3 : s.r11 + s.di = s.ax) (h4 : D ≤ s.r11 + off) (h7 : D < T) : Copies arch W Q .L_double s := by
  cases arch <;> (
  open_w; zs
  exact .jmp (doubleLoop hq _ T w' hD hA h0 hk h1 h2 h3 h4 hk (by (try dsimp only); omega) (by (try dsimp only); omega) h7))

theorem multiple (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D + 8 = s.ax)
    (hA : Agree M D off s.m s.ax) (hk : Mul off s.di) (h2 : s.di < 8 + off) (h1 : off < 8)
    (h7 : D < T) : Copies arch W Q .L_multiple s := by
  generalize hj : 8 - s.di = j
  induction j using Nat.strongRecOn generalizing s with
  | _ j ih =>
  cases arch <;> (
  open_w; zs; zj h
  · uz; zs; zj h'
    · exact wildDone hq _ T w' (by bytes0)
    · refine .jmp (double hq _ T w' ?_ hA ?_ hk ?_ ?_ ?_ ?_ h7) <;> (try dsimp only) <;> omega
  · zs
    refine .jmp (ih _ ?_ _ w' hD hA (hk.add (Mul.one.of_eq e10)) ?_ rfl) <;> (try dsimp only) <;> omega)

set_option maxHeartbeats 1000000 in
theorem far (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D = s.ax)
    (hA : Agree M D off s.m s.ax) (h1 : s.di = off) (h2 : 32 ≤ off) (h3 : s.r11 + off = s.ax) (h7 : D < T) :
    Copies arch W Q .L_far s := by
  have hk : Mul off s.di := Mul.one.of_eq h1
  have hk2 : Mul off (s.di + s.di) := hk.add hk
  cases arch <;> (
  open_w; zs; zj h
  · refine farLong hq _ T w' ?_ ?_ hk ?_ ?_ ?_ ?_ <;> (try dsimp only) <;> first | omega | exact hA
  zs; zj h'
  · refine farLoop hq _ T off w' ?_ ?_ ?_ Mul.one h2 ?_ ?_ <;> (try dsimp only) <;> first | omega | exact hA
  zm; cut (s.ax + 32), hk
  zm; cut (s.ax + s.di), hk
  zm; cut (s.ax + s.di + 32), hk2
  zm; cut (s.ax + s.di + 64), hk2
  zm; cut (s.ax + s.di + 96), hk2
  zm; cut (s.ax + s.di + s.di + s.di), hk2
  zs
  refine .jmp (farLong hq _ T w' ?_ ?_ (hk2.add hk2) ?_ ?_ ?_ ?_) <;> (try dsimp only) <;> first | omega | bytes0)

set_option maxHeartbeats 1000000 in
theorem noSplat (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D = s.ax)
    (hA : Agree M D off s.m s.ax) (h3 : s.r11 + off = s.ax) (h7 : D < T) : Copies arch W Q .L_noSplat s := by
  have ho : Mul off off := Mul.one
  cases arch <;> (
  open_w; zs; zj h
  · exact far hq _ T w' hD hA e10 (by omega) h3 h7
  zs; zj h'
  · refine double hq _ T w' ?_ hA ?_ (ho.of_eq e10) ?_ ?_ ?_ ?_ h7 <;> (try dsimp only) <;> omega
  zm; cut (s.ax + 1), ho
  zm; cut (s.ax + 2), ho
  zm; cut (s.ax + 3), ho
  zm; cut (s.ax + 4), ho
  zm; cut (s.ax + 5), ho
  zm; cut (s.ax + 6), ho
  zm; cut (s.ax + 7), ho
  zm; cut (s.ax + 8), ho
  zs
  refine .jmp (multiple hq _ T w' ?_ ?_ (ho.of_eq e10) ?_ ?_ h7) <;> (try dsimp only) <;> first | omega | bytes0)

theorem splat (hq : Lands D off n M Q) (s : St) (T : Nat) (w : Wild W D off n s T) (hD : D = s.ax)
    (hA : Agree M D off s.m s.ax) (h7 : D < T) (h8 : Mul off 8)
    (hv : ∀ j, j < 8 → byteOf s.di j = spec M D off (D + j)) : Copies arch W Q .L_splat s := by
  cases arch <;> (
  open_w; zs
  refine .jmp (tile hq _ T D 0 w' ?_ hA ⟨?_, ?_, ?_, ?_⟩ Mul.zero ?_ ?_ (h8.mul 8) ?_ ?_ ?_ h7) <;> (try dsimp only) <;> first
    | omega
    | (intro j hj; rw [hv _ (by omega)]; first
        | exact spec_per o0 (h8.mul (j / 8)) (by omega) (by omega)
        | exact spec_per o0 (h8.mul (2 + j / 8)) (by omega) (by omega)
        | exact spec_per o0 (h8.mul (4 + j / 8)) (by omega) (by omega)
        | exact spec_per o0 (h8.mul (6 + j / 8)) (by omega) (by omega)))

end Lz4.Decode
