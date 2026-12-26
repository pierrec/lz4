import Lz4.Contract.HC
/-! What the proofs about the HC match finder and the Go code around it share: the tables, and which matches the Go code may choose. -/
namespace Lz4.Hc
open Lz4.Block (Byte)

/-! ### The tables -/
def Tabs.setHash (t : Tabs) (h p : Nat) : Tabs := { t with hash := fun i => if i = h then p else t.hash i }
def Tabs.setChain (t : Tabs) (p v : Nat) : Tabs := { t with chain := fun i => if i = p % 65536 then v else t.chain i }
theorem Tabs.Ok.mono {t S a b'} (h : Tabs.Ok t S a) (hab : a ≤ b') : Tabs.Ok t S b' :=
  ⟨fun p hp => Nat.lt_of_lt_of_le (h.lt p hp) hab, h.hash, fun p hp hl => h.chain p hp (by omega)⟩
/-- `Tabs.Ok` and `Tabs.Hashed` see only the first 65,536 entries. -/
theorem Tabs.Ok.congr {t t' : Tabs} {S a} (o : t.Ok S a) (e1 : ∀ i, i < 65536 → t'.hash i = t.hash i) (e2 : ∀ i, i < 65536 → t'.chain i = t.chain i) : t'.Ok S a :=
  ⟨o.lt, fun i hi => by rw [e1 i hi]; exact o.hash i hi, fun p hp hl => by rw [e2 _ (Nat.mod_lt _ (by decide))]; exact o.chain p hp hl⟩
theorem Tabs.Hashed.congr {src : List Byte} {t t' : Tabs} (o : t.Hashed src) (e : ∀ i, i < 65536 → t'.hash i = t.hash i) : t'.Hashed src := fun i hi => by
  rw [e i hi]; exact o i hi
theorem Tabs.Ok.setHash {t S a} (h : Tabs.Ok t S a) {i p} (hp : S p) : Tabs.Ok (t.setHash i p) S a := by
  refine ⟨h.lt, fun j hj => ?_, h.chain⟩
  simp only [Tabs.setHash]; split
  · exact .inr hp
  · exact h.hash j hj
theorem Tabs.Ok.setChain {t S a} (h : Tabs.Ok t S a) {p v} (hp : a ≤ p) (hv : v = 0 ∨ S v) : Tabs.Ok (t.setChain p v) (fun q => S q ∨ q = p) (p + 1) := by
  refine ⟨fun q hq => ?_, fun j hj => (h.hash j hj).imp id .inl, fun q hq hl => ?_⟩
  · rcases hq with hq | hq
    · have := h.lt q hq; omega
    · omega
  · simp only [Tabs.setChain]
    rcases hq with hq | hq
    · have := h.lt q hq
      rw [ite_eq_right (by omega)]
      exact (h.chain q hq (by omega)).imp id fun ⟨a, b⟩ => ⟨.inl a, b⟩
    · subst hq; rw [ite_eq_left rfl]
      exact hv.imp id fun hv => ⟨.inl hv, by have := h.lt v hv; omega⟩

/-! ### Matches -/
/-- `m.pos + m.mLen` -/
@[reducible] def Match.stop (m : Match) : Nat := m.pos + m.len
/-- `after`: `gap` is never negative. -/
def Match.after (m m1 : Match) : Match :=
  let gap := m.pos - m1.pos
  if gap < 18 then
    let d := min (min m1.len 18) (gap + m.len - 4) - gap
    if 0 < d then ⟨m.pos + d, m.len - d, m.off⟩ else m
  else m
/-- `until` -/
def Match.until (m : Match) (pos : Nat) : Match := { m with len := min m.len (pos - m.pos) }

/-- What is left of a match without its first `d` bytes, or from its start. -/
theorem Match.Ok.drop {src p n o} (h : Match.Ok src ⟨p, n, o⟩) {d} (hd : d + 4 ≤ n) (hs : p + d + 12 ≤ src.length) : Match.Ok src ⟨p + d, n - d, o⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at *
  refine ⟨by dsimp only; omega, h2, h3, by dsimp only; omega, fun i hi => ?_, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only at *
  rw [Nat.add_assoc]; exact h5 (d + i) (by omega)
theorem Match.Ok.until {src m} (h : Match.Ok src m) {p} (hp : m.pos + 4 ≤ p) : Match.Ok src (m.until p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, h2, h3, h4, fun i hi => h5 i ?_, h6, ?_⟩ <;> simp only [Match.until] at * <;> omega
/-- `after` moves only the start, and leaves room for `m1`. -/
theorem after_ok {src m m1} (h : Match.Ok src m) (h1 : Match.Ok src m1) (hp : m1.pos ≤ m.pos) (hg : m1.pos + 8 ≤ m.pos + m.len) (he : m1.stop + 12 ≤ src.length) :
    Match.Ok src (m.after m1) ∧ (m.after m1).stop = m.stop ∧ m.pos ≤ (m.after m1).pos ∧ m1.pos + 4 ≤ (m.after m1).pos ∧
      ((m.after m1).pos = m.pos ∧ (m.after m1).len = m.len ∨ (m.after m1).pos ≤ m1.stop) := by
  obtain ⟨p, n, o⟩ := m
  have l := h.len; have l1 := h1.len
  dsimp only [Match.stop] at l hp hg he
  unfold Match.after; dsimp only [Match.stop]
  split
  · split
    · refine ⟨h.drop (by omega) (by omega), ?_, ?_, ?_, .inr ?_⟩ <;> dsimp only <;> omega
    · refine ⟨h, rfl, Nat.le_refl _, ?_, .inl ⟨rfl, rfl⟩⟩; dsimp only; omega
  · refine ⟨h, rfl, Nat.le_refl _, ?_, .inl ⟨rfl, rfl⟩⟩; dsimp only; omega

/-! ### The loop of `compressBlockHC` -/
/-- What holds at `search2` of the matches that it may still use. The last one ends past what the tables reach. -/
def Search2 (src : List Byte) (start anchor : Nat) (m0 m1 : Match) : Prop :=
  m0.Ok src ∧ m1.Ok src ∧ anchor ≤ m0.pos ∧ m0.pos ≤ m1.pos ∧ m1.pos ≤ m0.pos + 2 ∧ (m0 = m1 ∨ m0.len < m1.len) ∧ start + 3 ≤ m1.stop
/-- And at `search3`. -/
def Search3 (src : List Byte) (start anchor : Nat) (m1 m2 : Match) : Prop :=
  m1.Ok src ∧ m2.Ok src ∧ anchor ≤ m1.pos ∧ m1.pos ≤ m2.pos ∧ m1.pos + 8 ≤ m2.stop ∧
    (m2.pos ≤ m1.stop ∨ m2.pos ≤ m1.stop + 1 ∧ 6 ≤ m2.len) ∧ start + 3 ≤ m2.stop ∧ m1.stop + 12 ≤ src.length
variable {src : List Byte} {start start' a : Nat} {m m0 m1 m2 m3 : Match}

/-- `m` is one that `longer` found, from `low` on and longer than `longest`. -/
structure Match.One (src : List Byte) (m : Match) (low longest start : Nat) : Prop where
  ok : m.Ok src
  low : low ≤ m.pos
  long : longest < m.len
  lt : m.pos < start
  stop : start + 3 ≤ m.pos + m.len

theorem top_two (h : m.One src a 3 start) : Search2 src start a m m :=
  ⟨h.ok, h.ok, h.low, Nat.le_refl _, by omega, .inl rfl, h.stop⟩

/-- What `longer` asks for at `search2`. -/
theorem two_pre (w : Search2 src start a m0 m1) :
    start + 2 ≤ m1.pos + m1.len ∧ 4 ≤ m1.len ∧ m1.pos + m1.len + 5 ≤ src.length ∧ m1.Ok src ∧ a ≤ m1.pos := by
  obtain ⟨o0, o1, w1, w2, w3, w4, w5⟩ := w
  have l1 := o1.len; have e1 := o1.end_
  dsimp only [Match.stop] at w5
  exact ⟨by omega, l1, e1, o1, by omega⟩

/-- `search2` found `m2`. -/
theorem two_step (w : Search2 src start a m0 m1) (h : m2.One src m1.pos m1.len start') (s : start' + 1 ≤ m1.pos + m1.len)
    (z : m1.pos + m1.len + 12 ≤ src.length) {m : Match} (hm : m = if m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.len then m0 else m1) :
    if m2.pos < m.pos + 3 then Search2 src start' a m0 m2 else Search3 src start' a m m2 := by
  obtain ⟨o0, o1, w1, w2, w3, w4, w5⟩ := w
  have l0 := o0.len; have l1 := o1.len; have e1 := o1.end_
  obtain ⟨p1, p2, p3, p4, p5⟩ := h
  have l2 := p1.len
  dsimp only [Match.stop] at w5
  subst hm
  by_cases c1 : m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.len
  · rw [ite_eq_left c1]
    have w4 := w4.resolve_left fun e => by subst e; omega
    split
    · exact ⟨o0, p1, w1, by omega, by omega, .inr (by omega), p5⟩
    · exact ⟨o0, p1, w1, by omega, by dsimp only [Match.stop]; omega, by dsimp only [Match.stop]; omega, p5, by dsimp only [Match.stop]; omega⟩
  · rw [ite_eq_right c1]
    have w4 : m0.len ≤ m1.len := by rcases w4 with e | e; · rw [e]; exact Nat.le_refl _
                                    · omega
    split
    · exact ⟨o0, p1, w1, by omega, by omega, .inr (by omega), p5⟩
    · exact ⟨o1, p1, by omega, by omega, by dsimp only [Match.stop]; omega, by dsimp only [Match.stop]; omega, p5, by dsimp only [Match.stop]; omega⟩

/-- After `m2 = m2.after(m1)` at `search3`. -/
structure Mid (src : List Byte) (start a : Nat) (m1 m : Match) : Prop where
  o1 : m1.Ok src
  o2 : m.Ok src
  w1 : a ≤ m1.pos
  a3 : m1.pos + 4 ≤ m.pos
  near : m.pos ≤ m1.pos + m1.len ∨ m.pos ≤ m1.pos + m1.len + 1 ∧ 6 ≤ m.len
  st : start + 3 ≤ m.pos + m.len
  z : m1.pos + m1.len + 12 ≤ src.length
theorem three_mid (w : Search3 src start a m1 m2) : Mid src start a m1 (m2.after m1) := by
  obtain ⟨o1, o2', w1, w2, w3, w4, w5, w6⟩ := w
  obtain ⟨o2, a1, a2, a3, a4⟩ := after_ok o2' o1 w2 w3 w6
  dsimp only [Match.stop] at w4 w5 w6 a1 a4
  exact ⟨o1, o2, w1, a3, by omega, by omega, w6⟩

variable (w : Mid src start a m1 m)
include w
theorem Mid.until : (m1.until m.pos).Ok src ∧ (m1.until m.pos).pos + (m1.until m.pos).len ≤ m.pos ∧ a ≤ (m1.until m.pos).pos :=
  ⟨w.o1.until w.a3, by have := w.a3; simp only [Match.until]; omega, w.w1⟩
/-- `m3` starts before `m1` ends. -/
theorem Mid.left (h : m3.One src m.pos m.len start') (c : m3.pos < m1.pos + m1.len) : Search3 src start' a m1 m3 := by
  have := w.a3; have := w.o2.len; have := h.low; have := h.long
  exact ⟨w.o1, h.ok, w.w1, by omega, by dsimp only [Match.stop]; omega, .inl (by dsimp only [Match.stop]; omega), h.stop, w.z⟩
/-- `m3` starts right after `m1`, which is encoded. `m'` is what is left of `m`, or `m3` if that is too short. -/
theorem Mid.right (h : m3.One src m.pos m.len start') (c : ¬ m3.pos < m1.pos + m1.len) (c' : m3.pos < m1.pos + m1.len + 3) {m' : Match}
    (hm : m' = if m.pos < m1.pos + m1.len then (if m.len - (m1.pos + m1.len - m.pos) < 4 then m3 else ⟨m1.pos + m1.len, m.len - (m1.pos + m1.len - m.pos), m.off⟩) else m) :
    Search2 src start' (m1.pos + m1.len) m' m3 := by
  obtain ⟨o1, o2, w1, a3, near, st, z⟩ := w
  obtain ⟨p1, p2, p3, p4, p5⟩ := h
  have l1 := o1.len; have l2 := o2.len; have e2 := o2.end_; have l3 := p1.len
  subst hm
  by_cases c4 : m.pos < m1.pos + m1.len
  · rw [ite_eq_left c4]
    by_cases c5 : m.len - (m1.pos + m1.len - m.pos) < 4
    · rw [ite_eq_left c5]; exact ⟨p1, p1, by omega, Nat.le_refl _, by omega, .inl rfl, p5⟩
    · rw [ite_eq_right c5]
      have := o2.drop (d := m1.pos + m1.len - m.pos) (by omega) (by omega)
      rw [show m.pos + (m1.pos + m1.len - m.pos) = m1.pos + m1.len by omega] at this
      exact ⟨this, p1, Nat.le_refl _, by dsimp only; omega, by dsimp only; omega, .inr (by dsimp only; omega), p5⟩
  · rw [ite_eq_right c4]; exact ⟨o2, p1, by omega, p2, by omega, .inr p3, p5⟩
/-- `m3` starts later, so `m1` is encoded up to `m`. -/
theorem Mid.on (h : m3.One src m.pos m.len start') (c' : ¬ m3.pos < m1.pos + m1.len + 3) (s : start' + 2 ≤ m.pos + m.len) (z : m.pos + m.len + 12 ≤ src.length) :
    Search3 src start' ((m1.until m.pos).pos + (m1.until m.pos).len) m m3 := by
  have u := Mid.until w
  obtain ⟨o1, o2, w1, a3, near, st, z0⟩ := w
  obtain ⟨p1, p2, p3, p4, p5⟩ := h
  have l2 := o2.len
  exact ⟨o2, p1, u.2.1, p2, by dsimp only [Match.stop]; omega, .inl (by dsimp only [Match.stop]; omega), p5, by dsimp only [Match.stop]; omega⟩
end Lz4.Hc
