import Lean.Elab.Parallel
import Lz4.Go.HCEncode
/-! # HC: the steps of the loop that chooses between matches -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option maxHeartbeats 64000000
set_option experimental.vcgen true
/-! The steps of `compressBlockHC`, about Go's values. -/
open Bridge (bytes bytes_len)
open Lz4.Hc (Match Mid)
variable {src dst d' : Slice UInt8} {m0 m1 m2 m3 m u : hcSeq} {seqs : Slice hcSeq} {start start' an an' di sn e n : Int64}

/-- `m` as numbers. -/
structure Nums (src : Slice UInt8) (m : hcSeq) : Prop where
  p : 0 ≤ m.pos.toInt
  l : 4 ≤ m.mLen.toInt
  o : 0 ≤ m.offset.toInt
  z : m.pos.toInt + m.mLen.toInt + 5 ≤ src.data.size
  ok : (HcGo.M (triple m)).Ok (bytes src)
theorem nums (p : HcGo.Pos (triple m)) (o : (HcGo.M (triple m)).Ok (bytes src)) : Nums src m := by
  have ⟨p0, p1, p2⟩ := p
  have p0 : 0 ≤ m.pos.toInt := p0
  have p1 : 0 ≤ m.mLen.toInt := p1
  have h1 : 4 ≤ m.mLen.toInt.toNat := o.len
  have h2 : m.pos.toInt.toNat + m.mLen.toInt.toNat + 5 ≤ (bytes src).length := o.end_
  rw [bytes_len] at h2
  exact ⟨p0, by omega, p2, by omega, o⟩
theorem Nums.pos (h : Nums src m) : HcGo.Pos (triple m) := ⟨h.p, by have := h.l; show 0 ≤ m.mLen.toInt; omega, h.o⟩

/-- What `longer` found, as numbers. -/
theorem found_nums {low longest : Int64} (h : found src m low longest start) :
    Nums src m ∧ (HcGo.M (triple m)).One (bytes src) low.toInt.toNat longest.toInt.toNat start.toInt.toNat := ⟨nums h.1 h.2.ok, h.2⟩

/-! ### Encoding one match or two -/
theorem todo_one (w : written dst src di an) (h : Nums src m) (l : an.toInt ≤ m.pos.toInt) (hl : [m].length < 2 ^ 63) :
    todo dst src (Slice.ofList [m] hl) di an 0 an := by
  refine ⟨⟨w, Int.le_refl _, fun x hx => ?_, _, .cons (l := []) ?_ h.ok .nil⟩, rfl⟩
  · have : x = triple m := by simpa [Slice.ofList, triple] using hx
    rw [this]; exact h.pos
  · show an.toInt.toNat ≤ m.pos.toInt.toNat; omega
theorem todo_two (w : written dst src di an) (h : Nums src u) (l : an.toInt ≤ u.pos.toInt) (h' : Nums src m) (l' : u.pos.toInt + u.mLen.toInt ≤ m.pos.toInt)
    (hl : [u, m].length < 2 ^ 63) : todo dst src (Slice.ofList [u, m] hl) di an 0 an := by
  refine ⟨⟨w, Int.le_refl _, fun x hx => ?_, _, .cons (l := [HcGo.M (triple m)]) ?_ h.ok (.cons (l := []) ?_ h'.ok .nil)⟩, rfl⟩
  · have : x = triple u ∨ x = triple m := by simpa [Slice.ofList, triple] using hx
    rcases this with e | e <;> rw [e]
    · exact h.pos
    · exact h'.pos
  · show an.toInt.toNat ≤ u.pos.toInt.toNat; omega
  · show u.pos.toInt.toNat + u.mLen.toInt.toNat ≤ m.pos.toInt.toNat; have := h.l; have := h.p; have := h'.p; omega
theorem ends_one {hl : [m].length < 2 ^ 63} (h : ends (Slice.ofList [m] hl) an an') : an'.toInt = m.pos.toInt + m.mLen.toInt := h
theorem ends_two {hl : [u, m].length < 2 ^ 63} (h : ends (Slice.ofList [u, m] hl) an an') : an'.toInt = m.pos.toInt + m.mLen.toInt := h
/-- `seqs[:n]` -/
theorem firsts {b : Slice hcSeq} (n0 : 0 ≤ n.toInt) (nz : n.toInt ≤ seqs.data.size)
    (h : (b.data.size : Int) = n.toInt - (0 : Int64).toInt ∧ ∀ k : Nat, k < b.data.size → b.data[k]! = seqs.data[(0 : Int64).toInt.toNat + k]!) :
    (b.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)) = (seqs.data.toList.map fun s => (s.pos.toInt, s.mLen.toInt, s.offset.toInt)).take n.toInt.toNat := by
  have c : (0 : Int64).toInt = 0 := rfl
  obtain ⟨z, v⟩ := h
  rw [c] at z v
  rw [← List.map_take]; congr 1
  apply List.ext_getElem (by rw [List.length_take, Array.length_toList, Array.length_toList]; omega)
  intro k k1 k2
  rw [Array.length_toList] at k1
  have x := v k k1
  rw [show (0 : Int).toNat + k = k by omega, getElem!_pos b.data k k1, getElem!_pos seqs.data k (by omega)] at x
  rw [List.getElem_take, Array.getElem_toList, Array.getElem_toList, x]
theorem todo_list {longest : Int64} {b : Slice hcSeq} (w : written dst src di an) (h : finds src seqs n an longest start) (n0 : 0 ≤ n.toInt) (nz : n.toInt ≤ seqs.data.size)
    (hb : (b.data.size : Int) = n.toInt - (0 : Int64).toInt ∧ ∀ k : Nat, k < b.data.size → b.data[k]! = seqs.data[(0 : Int64).toInt.toNat + k]!) : todo dst src b di an 0 an := by
  obtain ⟨h1, e, h2, _⟩ := h
  show HcGo.Todo _ _ _ _ _ _ ∧ _
  rw [firsts n0 nz hb]
  exact ⟨⟨w, Int.le_refl _, fun m hm => (h1 m hm).1, e, h2⟩, rfl⟩
theorem ends_list {longest : Int64} {b : Slice hcSeq} (w : written dst src di an) (h : finds src seqs n an longest start) (z : (seqs.data.size : Int) = 64) (n0 : 0 ≤ n.toInt)
    (nz : n.toInt ≤ seqs.data.size) (hn : ¬ n < 64) (h' : ends b an an')
    (hb : (b.data.size : Int) = n.toInt - (0 : Int64).toInt ∧ ∀ k : Nat, k < b.data.size → b.data[k]! = seqs.data[(0 : Int64).toInt.toNat + k]!) : start.toInt ≤ an'.toInt := by
  have F := firsts n0 nz hb
  obtain ⟨h1, e, h2, h3⟩ := h
  have E := HcGo.End.of w.2.1 (fun m hm => (h1 m hm).1) h2
  have hn := mt lt64.2 hn
  have c64 : (64 : Int64).toInt = 64 := rfl
  have h3 := h3 (by rw [List.length_take, List.length_map, Array.length_toList]; omega)
  have h' : an'.toInt = HcGo.End _ _ := h'
  rw [h', F, E]; omega

/-! ### `search2` -/
theorem two_top (h : found src m an 3 start) : atSearch2 src m m start an := ⟨h.1, h.1, Lz4.Hc.top_two h.2⟩
theorem sub_small {x : Int64} {c : Int64} {k : Int} (hc : c.toInt = k) (k0 : 0 ≤ k ∧ k ≤ 100) (h0 : 0 ≤ x.toInt) : (x - c).toInt = x.toInt - k := by
  have := x.toInt_lt
  rw [sub64, hc] <;> rw [hc] <;> omega
theorem two_nums (w : atSearch2 src m0 m1 start an) : Nums src m0 ∧ Nums src m1 ∧ start.toInt + 2 ≤ m1.pos.toInt + m1.mLen.toInt ∧ an.toInt ≤ m1.pos.toInt := by
  obtain ⟨p0, p1, w⟩ := w
  have N0 := nums p0 w.1
  have N1 := nums p1 w.2.1
  have ⟨h1, _, _, _, h2⟩ := Lz4.Hc.two_pre w
  have h1 : start.toInt.toNat + 2 ≤ m1.pos.toInt.toNat + m1.mLen.toInt.toNat := h1
  have h2 : an.toInt.toNat ≤ m1.pos.toInt.toNat := h2
  have := N1.p; have := N1.l
  exact ⟨N0, N1, by omega, by omega⟩
/-- What each of the ways on from `search2` needs. -/
theorem two_step (w : atSearch2 src m0 m1 start an) (z : (src.data.size : Int) ≤ 2147483647) (h : found src m2 (conv m1.pos) (conv m1.mLen) start')
    (s : start'.toInt + 1 ≤ m1.pos.toInt + m1.mLen.toInt) (hz : m1.pos.toInt + m1.mLen.toInt + 12 ≤ src.data.size) :
    if m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.mLen then if m2.pos - m0.pos < 3 then atSearch2 src m0 m2 start' an else atSearch3 src m0 m2 start' an
    else if m2.pos - m1.pos < 3 then atSearch2 src m0 m2 start' an else atSearch3 src m1 m2 start' an := by
  have ⟨N0, N1, _, _⟩ := two_nums w
  have W : Lz4.Hc.Search2 (bytes src) start.toInt.toNat an.toInt.toNat (HcGo.M (triple m0)) (HcGo.M (triple m1)) := w.2.2
  have ⟨N2, O⟩ := found_nums h
  rw [conv_int32_int64, conv_int32_int64] at O
  have q0 := N0.p; have q1 := N1.p; have q2 := N2.p; have r0 := N0.l; have r1 := N1.l; have r2 := N2.l; have z0 := N0.z; have z1 := N1.z; have z2 := N2.z
  have c3 : (3 : Int32).toInt = 3 := rfl
  have start0 : 0 < start'.toInt := by have := O.lt; omega
  have a1 : (m1.pos + m0.mLen).toInt = m1.pos.toInt + m0.mLen.toInt := by
    obtain ⟨_, _, _, _, _, t, _⟩ := W
    have t : m0.mLen.toInt.toNat = m1.mLen.toInt.toNat ∨ m0.mLen.toInt.toNat < m1.mLen.toInt.toNat := t.imp (fun e => congrArg Match.len e) id
    exact add32 (by omega) (by omega)
  have b0 : (m2.pos - m0.pos).toInt = m2.pos.toInt - m0.pos.toInt := sub32 (by omega) (by omega)
  have b1 : (m2.pos - m1.pos).toInt = m2.pos.toInt - m1.pos.toInt := sub32 (by omega) (by omega)
  have step := Lz4.Hc.two_step W O (by show _ ≤ m1.pos.toInt.toNat + m1.mLen.toInt.toNat; omega) (by show m1.pos.toInt.toNat + m1.mLen.toInt.toNat + 12 ≤ _; rw [bytes_len]; omega) rfl
  have C : (m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.mLen) ↔ ((HcGo.M (triple m0)).pos < (HcGo.M (triple m1)).pos ∧ (HcGo.M (triple m2)).pos < (HcGo.M (triple m1)).pos + (HcGo.M (triple m0)).len) := by
    rw [lt32, lt32, a1]
    show _ ↔ (m0.pos.toInt.toNat < m1.pos.toInt.toNat ∧ m2.pos.toInt.toNat < m1.pos.toInt.toNat + m0.mLen.toInt.toNat)
    omega
  by_cases c : m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.mLen
  · rw [ite_eq_left c]
    rw [ite_eq_left (C.1 c)] at step
    by_cases c' : m2.pos - m0.pos < 3
    · rw [ite_eq_left c']
      have k := lt32.1 c'; rw [b0, c3] at k
      rw [ite_eq_left (by show m2.pos.toInt.toNat < m0.pos.toInt.toNat + 3; omega)] at step
      exact ⟨N0.pos, N2.pos, step⟩
    · rw [ite_eq_right c']
      have k := mt lt32.2 c'; rw [b0, c3] at k
      rw [ite_eq_right (by show ¬ m2.pos.toInt.toNat < m0.pos.toInt.toNat + 3; omega)] at step
      exact ⟨N0.pos, N2.pos, step⟩
  · rw [ite_eq_right c]
    rw [ite_eq_right (mt C.2 c)] at step
    by_cases c' : m2.pos - m1.pos < 3
    · rw [ite_eq_left c']
      have k := lt32.1 c'; rw [b1, c3] at k
      rw [ite_eq_left (by show m2.pos.toInt.toNat < m1.pos.toInt.toNat + 3; omega)] at step
      exact ⟨N0.pos, N2.pos, step⟩
    · rw [ite_eq_right c']
      have k := mt lt32.2 c'; rw [b1, c3] at k
      rw [ite_eq_right (by show ¬ m2.pos.toInt.toNat < m1.pos.toInt.toNat + 3; omega)] at step
      exact ⟨N1.pos, N2.pos, step⟩

/-! ### `search3` -/
/-- After `m = m2.after(m1)`. -/
structure Three (src : Slice UInt8) (m1 m : hcSeq) (start an : Int64) : Prop where
  n1 : Nums src m1
  n : Nums src m
  mid : Mid (bytes src) start.toInt.toNat an.toInt.toNat (HcGo.M (triple m1)) (HcGo.M (triple m))
  a : an.toInt ≤ m1.pos.toInt
  gap : m1.pos.toInt + 4 ≤ m.pos.toInt
  st : start.toInt + 3 ≤ m.pos.toInt + m.mLen.toInt
  z : m1.pos.toInt + m1.mLen.toInt + 12 ≤ src.data.size
theorem three_nums (w : atSearch3 src m1 m2 start an) : Nums src m1 ∧ Nums src m2 ∧ m1.pos.toInt ≤ m2.pos.toInt := by
  obtain ⟨p1, p2, w⟩ := w
  have N1 := nums p1 w.1
  have N2 := nums p2 w.2.1
  have h : m1.pos.toInt.toNat ≤ m2.pos.toInt.toNat := w.2.2.2.1
  have := N2.p
  exact ⟨N1, N2, by omega⟩
theorem three (w : atSearch3 src m1 m2 start an) (h : isAfter m2 m1 m) : Three src m1 m start an := by
  have ⟨N1, N2, _⟩ := three_nums w
  obtain ⟨h, h1, h2, h3⟩ := h
  have h : HcGo.M (triple m) = (HcGo.M (triple m2)).after (HcGo.M (triple m1)) := h
  have M : Mid (bytes src) start.toInt.toNat an.toInt.toNat (HcGo.M (triple m1)) ((HcGo.M (triple m2)).after (HcGo.M (triple m1))) := Lz4.Hc.three_mid w.2.2
  rw [← h] at M
  have N := nums ⟨h1, h2, by rw [show (triple m).2.2 = (triple m2).2.2 from h3]; exact N2.o⟩ M.o2
  have a : an.toInt.toNat ≤ m1.pos.toInt.toNat := M.w1
  have g : m1.pos.toInt.toNat + 4 ≤ m.pos.toInt.toNat := M.a3
  have s : start.toInt.toNat + 3 ≤ m.pos.toInt.toNat + m.mLen.toInt.toNat := M.st
  have z : m1.pos.toInt.toNat + m1.mLen.toInt.toNat + 12 ≤ (bytes src).length := M.z
  rw [bytes_len] at z
  have := N1.p; have := N1.l; have := N.p; have := N.l
  exact ⟨N1, N, M, by omega, by omega, by omega, by omega⟩

/-- `u` is `m1.until(m.pos)`. -/
theorem Three.until (w : Three src m1 m start an) (h : isUntil m1 m.pos u) : Nums src u ∧ an.toInt ≤ u.pos.toInt ∧ u.pos.toInt + u.mLen.toInt ≤ m.pos.toInt ∧
    HcGo.M (triple u) = (HcGo.M (triple m1)).until (HcGo.M (triple m)).pos := by
  have h : triple u = _ := h
  have h1 : u.pos.toInt = m1.pos.toInt := congrArg (·.1) h
  have h2 : u.mLen.toInt = min m1.mLen.toInt (m.pos.toInt - m1.pos.toInt) := congrArg (·.2.1) h
  have h3 : u.offset.toInt = m1.offset.toInt := congrArg (·.2.2) h
  have q1 := w.n1.p; have q2 := w.n1.l; have q3 := w.gap; have q4 := w.a
  have E : HcGo.M (triple u) = (HcGo.M (triple m1)).until (HcGo.M (triple m)).pos := by
    show (⟨u.pos.toInt.toNat, u.mLen.toInt.toNat, u.offset.toInt.toNat⟩ : Match) = ⟨m1.pos.toInt.toNat, min m1.mLen.toInt.toNat (m.pos.toInt.toNat - m1.pos.toInt.toNat), m1.offset.toInt.toNat⟩
    rw [h1, h2, h3]; congr 1; omega
  refine ⟨nums ⟨by show 0 ≤ u.pos.toInt; omega, by show 0 ≤ u.mLen.toInt; omega, by show 0 ≤ u.offset.toInt; rw [h3]; exact w.n1.o⟩ ?_, by omega, by omega, E⟩
  rw [E]; exact w.mid.until.1

theorem Three.found (_w : Three src m1 m start an) (h : internal.lz4block.found src m3 (conv m.pos) (conv m.mLen) start') :
    Nums src m3 ∧ (HcGo.M (triple m3)).One (bytes src) (HcGo.M (triple m)).pos (HcGo.M (triple m)).len start'.toInt.toNat := by
  have ⟨N, O⟩ := found_nums h
  rw [conv_int32_int64, conv_int32_int64] at O
  exact ⟨N, O⟩
theorem Three.left (w : Three src m1 m start an) (z : (src.data.size : Int) ≤ 2147483647) (h : internal.lz4block.found src m3 (conv m.pos) (conv m.mLen) start') (c : m3.pos < m1.pos + m1.mLen) :
    atSearch3 src m1 m3 start' an := by
  have ⟨N, O⟩ := w.found h
  have q1 := w.n1.p; have q2 := w.n1.l; have q3 := w.n1.z; have q4 := N.p
  have c := lt32.1 c; rw [add32 (by omega) (by omega)] at c
  exact ⟨w.n1.pos, N.pos, w.mid.left O (by show m3.pos.toInt.toNat < m1.pos.toInt.toNat + m1.mLen.toInt.toNat; omega)⟩
theorem stop3 (n1 : Nums src m1) (z : (src.data.size : Int) ≤ 2147483647) : (m1.pos + m1.mLen).toInt = m1.pos.toInt + m1.mLen.toInt ∧
    (m1.pos + m1.mLen + 3).toInt = m1.pos.toInt + m1.mLen.toInt + 3 := by
  have q1 := n1.p; have q2 := n1.l; have q3 := n1.z
  have c3 : (3 : Int32).toInt = 3 := rfl
  have e : (m1.pos + m1.mLen).toInt = m1.pos.toInt + m1.mLen.toInt := add32 (by omega) (by omega)
  exact ⟨e, by rw [add32, e, c3] <;> rw [e, c3] <;> omega⟩
/-- `m3` is right after `m1`: the three things that `m0` may be. -/
theorem Three.right (w : Three src m1 m start an) (z : (src.data.size : Int) ≤ 2147483647) (h : internal.lz4block.found src m3 (conv m.pos) (conv m.mLen) start')
    (c : ¬ m3.pos < m1.pos + m1.mLen) (c' : m3.pos < m1.pos + m1.mLen + 3) (e : an'.toInt = m1.pos.toInt + m1.mLen.toInt) :
    if 0 < m1.pos + m1.mLen - m.pos then
      if m.mLen - (m1.pos + m1.mLen - m.pos) < 4 then atSearch2 src m3 m3 start' an'
      else atSearch2 src { pos := m.pos + (m1.pos + m1.mLen - m.pos), mLen := m.mLen - (m1.pos + m1.mLen - m.pos), offset := m.offset } m3 start' an'
    else atSearch2 src m m3 start' an' := by
  have ⟨N, O⟩ := w.found h
  have ⟨e1, e3⟩ := stop3 w.n1 z
  have q1 := w.n1.p; have q2 := w.n1.l; have q3 := w.n1.z; have q4 := N.p; have q5 := w.n.p; have q6 := w.n.l; have q7 := w.n.z
  have c4 : (4 : Int32).toInt = 4 := rfl
  have c0 : (0 : Int32).toInt = 0 := rfl
  have c := mt lt32.2 c; rw [e1] at c
  have c' := lt32.1 c'; rw [e3] at c'
  have dd : (m1.pos + m1.mLen - m.pos).toInt = m1.pos.toInt + m1.mLen.toInt - m.pos.toInt := by rw [sub32, e1] <;> rw [e1] <;> omega
  have R := w.mid.right O (by show ¬ m3.pos.toInt.toNat < m1.pos.toInt.toNat + m1.mLen.toInt.toNat; omega) (by show m3.pos.toInt.toNat < m1.pos.toInt.toNat + m1.mLen.toInt.toNat + 3; omega) rfl
  have a : an'.toInt.toNat = (HcGo.M (triple m1)).pos + (HcGo.M (triple m1)).len := by show _ = m1.pos.toInt.toNat + m1.mLen.toInt.toNat; omega
  by_cases k : 0 < m1.pos + m1.mLen - m.pos
  · rw [ite_eq_left k]
    have k := lt32.1 k; rw [dd, c0] at k
    have d2 : (m.mLen - (m1.pos + m1.mLen - m.pos)).toInt = m.mLen.toInt - (m1.pos.toInt + m1.mLen.toInt - m.pos.toInt) := by rw [sub32, dd] <;> rw [dd] <;> omega
    have d1 : (m.pos + (m1.pos + m1.mLen - m.pos)).toInt = m1.pos.toInt + m1.mLen.toInt := by rw [add32, dd] <;> (try rw [dd]) <;> omega
    rw [ite_eq_left (by show m.pos.toInt.toNat < m1.pos.toInt.toNat + m1.mLen.toInt.toNat; omega)] at R
    by_cases k' : m.mLen - (m1.pos + m1.mLen - m.pos) < 4
    · rw [ite_eq_left k']
      have k' := lt32.1 k'; rw [d2, c4] at k'
      rw [ite_eq_left (by show m.mLen.toInt.toNat - (m1.pos.toInt.toNat + m1.mLen.toInt.toNat - m.pos.toInt.toNat) < 4; omega)] at R
      exact ⟨N.pos, N.pos, by show Lz4.Hc.Search2 _ _ an'.toInt.toNat _ _; rw [a]; exact R⟩
    · rw [ite_eq_right k']
      have k' := mt lt32.2 k'; rw [d2, c4] at k'
      rw [ite_eq_right (by show ¬ m.mLen.toInt.toNat - (m1.pos.toInt.toNat + m1.mLen.toInt.toNat - m.pos.toInt.toNat) < 4; omega)] at R
      refine ⟨⟨by show 0 ≤ (m.pos + (m1.pos + m1.mLen - m.pos)).toInt; omega, by show 0 ≤ (m.mLen - (m1.pos + m1.mLen - m.pos)).toInt; omega, w.n.o⟩, N.pos, ?_⟩
      have E : HcGo.M ((m.pos + (m1.pos + m1.mLen - m.pos)).toInt, (m.mLen - (m1.pos + m1.mLen - m.pos)).toInt, m.offset.toInt) =
          (⟨(HcGo.M (triple m1)).pos + (HcGo.M (triple m1)).len, (HcGo.M (triple m)).len - ((HcGo.M (triple m1)).pos + (HcGo.M (triple m1)).len - (HcGo.M (triple m)).pos), (HcGo.M (triple m)).off⟩ : Match) := by
        show (⟨(m.pos + (m1.pos + m1.mLen - m.pos)).toInt.toNat, (m.mLen - (m1.pos + m1.mLen - m.pos)).toInt.toNat, m.offset.toInt.toNat⟩ : Match) =
          ⟨m1.pos.toInt.toNat + m1.mLen.toInt.toNat, m.mLen.toInt.toNat - (m1.pos.toInt.toNat + m1.mLen.toInt.toNat - m.pos.toInt.toNat), m.offset.toInt.toNat⟩
        rw [d1, d2]; congr 1 <;> omega
      show Lz4.Hc.Search2 _ _ an'.toInt.toNat (HcGo.M _) _
      dsimp only
      rw [E, a]; exact R
  · rw [ite_eq_right k]
    have k := mt lt32.2 k; rw [dd, c0] at k
    rw [ite_eq_right (by show ¬ m.pos.toInt.toNat < m1.pos.toInt.toNat + m1.mLen.toInt.toNat; omega)] at R
    exact ⟨w.n.pos, N.pos, by show Lz4.Hc.Search2 _ _ an'.toInt.toNat _ _; rw [a]; exact R⟩
/-- `m3` starts later. -/
theorem Three.on (w : Three src m1 m start an) (z : (src.data.size : Int) ≤ 2147483647) (h : internal.lz4block.found src m3 (conv m.pos) (conv m.mLen) start')
    (c : ¬ m3.pos < m1.pos + m1.mLen + 3) (s : start'.toInt + 2 ≤ m.pos.toInt + m.mLen.toInt) (hz : m.pos.toInt + m.mLen.toInt + 12 ≤ src.data.size)
    (hu : isUntil m1 m.pos u) (e : an'.toInt = u.pos.toInt + u.mLen.toInt) : atSearch3 src m m3 start' an' := by
  have ⟨N, O⟩ := w.found h
  have ⟨U1, U2, U3, U⟩ := w.until hu
  have ⟨e1, e3⟩ := stop3 w.n1 z
  have q1 := w.n1.p; have q2 := w.n1.l; have q4 := N.p; have q5 := w.n.p; have q6 := w.n.l; have q8 := U1.p; have q9 := U1.l
  have c := mt lt32.2 c; rw [e3] at c
  have R := w.mid.on O (by show ¬ m3.pos.toInt.toNat < m1.pos.toInt.toNat + m1.mLen.toInt.toNat + 3; omega) (by show _ ≤ m.pos.toInt.toNat + m.mLen.toInt.toNat; omega)
    (by show m.pos.toInt.toNat + m.mLen.toInt.toNat + 12 ≤ _; rw [bytes_len]; omega)
  rw [← U] at R
  have a : an'.toInt.toNat = (HcGo.M (triple u)).pos + (HcGo.M (triple u)).len := by show _ = u.pos.toInt.toNat + u.mLen.toInt.toNat; omega
  rw [← a] at R
  exact ⟨w.n.pos, N.pos, R⟩
/-! What the proof of `compressBlockHC` uses for its conditions. -/
open Lean Elab Tactic Meta in
/-- `go_split_ands`, which takes minutes on the many hypotheses here, with all of the `∧` in one step. -/
elab "split_ands" : tactic => do
  liftMetaTactic1 fun g => g.withContext do
    let mut todo := #[]
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      if !d.isImplementationDetail && t.isAppOfArity ``And 2 then todo := todo.push (d.toExpr, t)
    let old := todo.map (·.1.fvarId!)
    let mut hs := #[]
    let mut i := 0
    while h : i < todo.size do
      let (e, t) := todo[i]
      i := i + 1
      let (a, b) := (t.appFn!.appArg!, t.appArg!)
      for (e, t) in [(mkApp3 (mkConst ``And.left) a b e, a), (mkApp3 (mkConst ``And.right) a b e, b)] do
        if t.isAppOfArity ``And 2 then todo := todo.push (e, t)
        else hs := hs.push { userName := ← mkFreshUserName `h, type := t, value := e }
    let (_, g) ← g.assertHypotheses hs
    g.tryClearMany old
  evalTactic (← `(tactic| go_split_ands))
open Lean Meta in
/-- `e`, with its proof in place of each lemma that `env` lacks. -/
partial def inlineNew (env : Environment) (e : Expr) : MetaM Expr := do
  if e.getUsedConstants.all (env.contains ·) then return e
  let now ← getEnv
  inlineNew env <| e.replace fun
    | .const n us => if env.contains n then none else (now.find? n).bind fun c => (c.value? (allowOpaque := true)).map (·.instantiateLevelParams c.levelParams us)
    | _ => none
open Lean Elab Tactic Meta in
/-- `each t` proves each goal with `t`, as a lemma of its own, and then forgets how. All of them at once need 11 GB.
It runs four tasks, on any number of processors, because each needs memory. -/
elab "each " t:tacticSeq : tactic => withEnableInfoTree false do
  let env ← getEnv
  let gs := (← getUnsolvedGoals).toArray
  let prove (g : MVarId) : TacticM Closure.MkValueTypeClosureResult := do
    setGoals [g]
    withoutRecover (evalTactic t)
    let left ← getUnsolvedGoals
    unless left.isEmpty do throwError "unsolved goals\n{goalsToMessageData left}"
    -- The other tasks, and what follows, do not see the lemmas that `t` made.
    let v ← g.withContext do Closure.mkValueTypeClosure (← instantiateMVars (← g.getType)) (← inlineNew env (← instantiateMVars (mkMVar g))) false
    -- Lean logged an error in place of this part of the proof, and `s.restore` below forgets what it logged.
    if v.value.hasSorry then throwError "{(← Core.getMessageLog).toList.map (·.data)}\n{g}"
    return v
  let done ← TacticM.par' <| (List.range 4).map fun k => do
    let s ← saveState
    let mut out := []
    for i in [k:gs.size:4] do
      let r ← try Except.ok <$> prove gs[i]! catch e => pure (.error e)
      out := (gs[i]!, r) :: out
      s.restore
    return out
  let mut failed := false
  for d in done do
    match d with
    | .error e => logException e; failed := true -- It ran out of heartbeats, for example.
    | .ok d => for (g, r) in d do
      match r with
      | .ok v => g.assign (mkAppN (mkConst (← mkAuxLemma v.levelParams.toList v.type v.value) v.levelArgs.toList) v.exprArgs)
      | .error e => logException e; failed := true
  if failed then throwAbortTactic
  setGoals []
open Lean Elab Tactic Meta in
/-- `mp_all` adds `q` for hypotheses `p → q` and `p`. -/
elab "mp_all" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let .forallE _ a b _ := ty | continue
    if b.hasLooseBVars then continue
    unless ← isProp a do continue
    let some h ← (← getLCtx).findDeclM? fun e => do
        if e.isImplementationDetail then return none
        if ← withReducible (isDefEq e.type a) then return some e.fvarId else return none
      | continue
    liftMetaTactic fun g => do
      let (_, g') ← (← g.assert (← mkFreshUserName `hmp) b (mkApp (mkFVar d.fvarId) (mkFVar h))).intro1
      return [g']
open Bridge (bytes bytes_len)
variable {src dst d' : Slice UInt8} {m0 m1 m2 m3 m u : hcSeq} {seqs a b c r : Slice hcSeq} {start start' an an' di sn e n : Int64}
theorem i0 : (0 : Int64).toInt = 0 := rfl
theorem i1 : (1 : Int64).toInt = 1 := rfl
theorem i2 : (2 : Int64).toInt = 2 := rfl
theorem i3 : (3 : Int64).toInt = 3 := rfl
theorem i14 : (14 : Int64).toInt = 14 := rfl
theorem i64 : (64 : Int64).toInt = 64 := rfl
theorem z32 {x : Int32} : (x = 0) = (x.toInt = 0) := propext ⟨fun h => by rw [h]; rfl, fun h => Int32.toInt_inj.1 h⟩
theorem e12 : ((1 : Int64) = 2) = False := by simp
theorem e21 : ((2 : Int64) = 1) = False := by simp
theorem lenH (s : Slice hcSeq) : s.len.toInt = s.data.size := Slice.toInt_len s
theorem sn_len' (h : (src.data.size : Int) ≤ 2147483647) : (src.len - 14).toInt = src.data.size - 14 := by
  have L := len64 src
  rw [sub64, L, i14] <;> rw [L, i14] <;> omega
theorem start0 {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {src : Slice UInt8} (h : sound (some t) src 0) : t.start = 0 := h.2.1
theorem written0 : written dst src 0 0 := ⟨Int.le_refl _, Int.le_refl _, Int.natCast_nonneg _, .nil⟩
theorem ends_at (h : n.toInt = m.pos.toInt + m.mLen.toInt) (N : Nums src m) :
    (n - 2).toInt = m.pos.toInt + m.mLen.toInt - 2 ∧ (n - 3).toInt = m.pos.toInt + m.mLen.toInt - 3 := by
  have := N.p; have := N.l
  exact ⟨h ▸ sub_small i2 (by decide) (by omega), h ▸ sub_small i3 (by decide) (by omega)⟩
theorem Nums.all (N : Nums src m) : 0 ≤ m.pos.toInt ∧ 4 ≤ m.mLen.toInt ∧ m.pos.toInt + m.mLen.toInt + 5 ≤ src.data.size := ⟨N.p, N.l, N.z⟩
theorem written_an (w : written dst src di an) : 0 ≤ an.toInt := w.2.1

/-- `seqs` after a call that wrote all of it. -/
theorem same_spliced (hb : (b.data.size : Int) = r.data.size) (hr : (r.data.size : Int) = a.data.size - 0) (h3 : c.data.size = a.data.size)
    (h4 : ∀ k : Nat, c.data[k]! = if (0 : Int).toNat ≤ k ∧ k < (a.data.size : Int).toNat then b.data[k - (0 : Int).toNat]! else a.data[k]!) : c = b := by
  have E : c.data = b.data := by
    apply Array.ext (by omega)
    intro k k1 k2
    have x := h4 k
    rw [ite_eq_left (by omega), getElem!_pos c.data k k1] at x
    rw [x, show k - (0 : Int).toNat = k by omega, getElem!_pos b.data k k2]
  cases c; cases b; cases E; rfl
theorem todo_list' {longest : Int64} {b : Slice hcSeq} (w : written dst src di an) (h : finds src seqs n an longest start) (n0 : 0 ≤ n.toInt) (nz : n.toInt ≤ seqs.data.size)
    (z : (b.data.size : Int) = n.toInt - 0) (v : ∀ k : Nat, k < b.data.size → b.data[k]! = seqs.data[(0 : Int).toNat + k]!) : todo dst src b di an 0 an := todo_list w h n0 nz ⟨z, v⟩
theorem ends_list' {longest : Int64} {b : Slice hcSeq} (w : written dst src di an) (h : finds src seqs n an longest start) (z : (seqs.data.size : Int) = 64) (n0 : 0 ≤ n.toInt)
    (nz : n.toInt ≤ seqs.data.size) (hn : ¬ n.toInt < 64) (h' : ends b an an') (zb : (b.data.size : Int) = n.toInt - 0)
    (v : ∀ k : Nat, k < b.data.size → b.data[k]! = seqs.data[(0 : Int).toNat + k]!) : start.toInt ≤ an'.toInt :=
  ends_list w h z n0 nz (mt lt64.1 hn) h' ⟨zb, v⟩

/-! ### The last literals -/
section
variable {d d0 dst a src : Slice UInt8} {n an r left i : Int64}
theorem written_valid (w : written d src n an) : valid d src n an ∧ 0 ≤ n.toInt := ⟨⟨w.2.2.2, by have := w.2.2.1; rwa [bytes_len] at this, w.2.1⟩, w.1⟩
theorem room' (h : n.toInt < d.data.size) : ¬ d.len ≤ n := fun c => by have := le64.1 c; rw [len64] at this; omega
theorem sub_zero64 (x : Int64) : x - 0 = x := by simp
theorem short_cap' (p : bounded src.len r) (h : d0.len < r) (e : (d.data.size : Int) = d0.data.size) : short d src :=
  short_cap p (q := true) (by simp [h]) e
theorem short_cap0 (p : bounded (src.len - 0) r) (h : (d0.data.size : Int) < r.toInt) (e : (d.data.size : Int) = d0.data.size) : short d src :=
  short_cap' (by simpa using p) (lt64.2 (by rw [len64]; exact h)) e
theorem zero_of {d src : Slice UInt8} (_p : bounded (src.len - 0) r) : valid d src 0 0 := valid_zero
/-- After `copy(dst[di:], src[anchor:])`, from its parts. -/
theorem block_copy {part tail r : Slice UInt8} (v : heads d src n an) (z : (src.data.size : Int) ≤ 2147483647) (z' : (d.data.size : Int) < 281474976710656)
    (h : ¬ d.len < n + src.len - an) (n1 : 0 < n.toInt)
    (pz : (part.data.size : Int) = d.len.toInt - n.toInt) (tz : (tail.data.size : Int) = src.len.toInt - an.toInt)
    (hi : i.toInt = ((min part.data.size tail.data.size : Nat) : Int))
    (pv : ∀ k : Nat, k < part.data.size → part.data[k]! = d.data[n.toInt.toNat + k]!)
    (tv : ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (rv : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (av : ∀ k : Nat, a.data[k]! = if n.toInt.toNat ≤ k ∧ k < d.len.toInt.toNat then r.data[k - n.toInt.toNat]! else d.data[k]!)
    (az : a.data.size = d.data.size) :
    block a src (n + i) ∧ 0 < (n + i).toInt := by
  have f := fits v (by omega) z' h; have ⟨s1, s2⟩ := heads_sizes v; have a0 := v.2.1
  have L := len64 src; have D := len64 d
  have l : (src.len - an).toInt = src.data.size - an.toInt := by rw [sub64, L] <;> rw [L] <;> omega
  have hi : i.toInt = src.data.size - an.toInt := by omega
  have e : (n + i).toInt = n.toInt + (src.data.size - an.toInt) := by rw [add64, hi] <;> rw [hi] <;> omega
  have C := copied_of (n := src.len - an) (hi := src.len) (lo := n) (top := d.len) (by omega) a0 (by omega) (by omega) rfl (by omega) pz tz tv pv rv av az
  refine ⟨⟨?_, by rw [e, az]; omega⟩, by omega⟩
  rw [e, show (n.toInt + (src.data.size - an.toInt)).toNat = n.toInt.toNat + ((bytes src).length - an.toInt.toNat) by rw [bytes_len]; omega]
  apply Bridge.headed_block v.2.2
  rw [bytes_len]
  refine Bridge.bytes_copied az (by omega) (by omega) fun k => ?_
  rw [C.2, l]
  by_cases c : n.toInt ≤ k ∧ (k : Int) < n.toInt + (src.data.size - an.toInt)
  · rw [ite_eq_left c, ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right c, ite_eq_right (by omega)]
end
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {src : Slice UInt8} {a : Int64}
theorem start_of (h : sound (some t) src a) : t.start = 0 := h.2.1
theorem usable_lost {h c : Slice T} (s : sound (some t) src a) (e : h.data.size = t.hashTable.data.size) (e' : c.data.size = t.chainTable.data.size) :
    usable (some { hashTable := h, chainTable := c, start := t.start }) :=
  ⟨by simp, e.trans s.2.2.1, e'.trans s.2.2.2.1, by show t.start.toInt = 0; rw [show t.start = 0 from s.2.1]; rfl, nofun⟩
theorem sound_usable {t : Option (hcTables T)} (h : sound t src a) : usable t :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, by show ((t.getD default).start).toInt = 0; rw [h.2.1]; rfl, nofun⟩
theorem sound_placed {t : Option (hcTables T)} (h : sound t src a) (l : a.toInt = 0 ∨ a.toInt + 3 ≤ src.data.size) : placed t src 0 :=
  h.2.2.placed (by rw [Bridge.bytes_len]; exact l)
end
end internal.lz4block
