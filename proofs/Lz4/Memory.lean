import Lz4.Machine
import Lz4.Contract
/-! How memory holds the machine's state, for any function on either architecture. `F` is where the frame's slots start, and FP is `p` above that. -/
namespace Lz4
open VG (Mem Addr Region InRegions)
open Lz4.Fast (upd le_put_same le_put_ne)
variable {A : Type}

/-- Where a function keeps what the machine has apart from memory: the numbers in its frame, of 8 bytes each from `F` on, the arguments,
in `na` bytes from FP, and the results, in the next `nr`. -/
structure Layout (A : Type) where
  p : Nat
  slots : List N
  off : A → Nat
  na : Nat
  nr : Nat
  /-- The slots start `g` above SP. A function that this one calls has the `S` bytes that end `g` below SP. -/
  g : Nat := 0
  S : Nat := 0
/-- The size of the slots, and where each is. -/
def Layout.q (L : Layout A) : Nat := 8 * L.slots.length
def Layout.slot (L : Layout A) (n : N) : Option Nat := if n ∈ L.slots then some (8 * L.slots.idxOf n) else none
def Out.pos : Out → Nat | .o0 => 0 | .o1 => 8 | .o2 => 16
theorem Out.pos_ne {r k : Out} (h : r ≠ k) : r.pos + 8 ≤ k.pos ∨ k.pos + 8 ≤ r.pos := by cases r <;> cases k <;> first | exact absurd rfl h | decide

structure Layout.Ok (L : Layout A) : Prop where
  pq : L.q ≤ L.p
  off : ∀ a, L.off a + 8 ≤ L.na
theorem Layout.Ok.slot {L : Layout A} (_ : L.Ok) (n k) (h : L.slot n = some k) : k + 8 ≤ L.q := by
  unfold Layout.slot at h; split at h
  · next m => cases h; have := List.idxOf_lt_length_of_mem m; unfold Layout.q; omega
  · cases h
theorem Layout.Ok.ne {L : Layout A} (_ : L.Ok) (n n' k k') (h : L.slot n = some k) (h' : L.slot n' = some k') (e : n ≠ n') : k + 8 ≤ k' ∨ k' + 8 ≤ k := by
  unfold Layout.slot at h h'; split at h <;> split at h'
  · next m m' =>
    cases h; cases h'
    have : L.slots.idxOf n ≠ L.slots.idxOf n' := fun q => e (by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem m), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem m')]; simp only [q])
    omega
  all_goals first | cases h; done | cases h'
/-- A call whose frame is so. -/
structure Lay (L : Layout A) (v : Call) : Prop where
  up : v.up = L.p
  fr : 0 < L.q → ⟨v.sp, L.q⟩ ∈ v.frame
  l : L.Ok

/-- What the machine has apart from memory: the frame, the results, the two tables, the list, and what a function that it calls uses. -/
def Hid (L : Layout A) (E : Env A) (F a : Nat) : Prop :=
  (F ≤ a ∧ a < F + L.q) ∨ (F + L.p + L.na ≤ a ∧ a < F + L.p + L.na + L.nr) ∨ (E.base .t ≤ a ∧ a < E.base .t + E.size .t * E.len .t) ∨
    (E.base .u ≤ a ∧ a < E.base .u + E.size .u * E.len .u) ∨ (E.q ≤ a ∧ a < E.q + E.nq) ∨
    (F - 2 * L.g - L.S ≤ a ∧ a < F - 2 * L.g)

structure Mr (L : Layout A) (E : Env A) (F : Nat) (m : Nat → VG.Byte) (s : St) : Prop where
  o : ∀ a, a < 18446744073709551616 → ¬ Hid L E F a → m a = s.m a
  sl : ∀ n k, L.slot n = some k → le m (F + k) 8 = s.get n
  tab : ∀ k h, h < E.len k → le m (E.base k + E.size k * h) (E.size k) = s.tab k h
  q : ∀ h, 4 * h + 4 ≤ E.nq → le m (E.q + 4 * h) 4 = s.q h
  arg : ∀ a, le m (F + L.p + L.off a) 8 = E.arg a
  out : ∀ r : Out, r.pos + 8 ≤ L.nr → le m (F + L.p + L.na + r.pos) 8 = s.out r

/-- Two ranges have no byte in common. -/
@[reducible] def Dj (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a
/-- What does not change: `rd` and `wr` are the regions that the caller lets the function use. -/
structure Fx (L : Layout A) (E : Env A) (F : Nat) (rd wr : List Region) : Prop where
  l : L.Ok
  size : ∀ k, E.size k = 2 ∨ E.size k = 4
  top : F + L.p + L.na + L.nr < 9223372036854775808
  thi : ∀ k, E.base k + E.size k * E.len k < 9223372036854775808
  qhi : E.q + E.nq < 9223372036854775808
  /-- What the function may load is there, and is not hidden. -/
  load : ∀ n w, E.rd n w → n + w ≤ 281474976710656 ∧ (∀ A : Addr, A.toNat = n → InRegions (rd ++ wr) A w) ∧ ∀ j, j < w → ¬ Hid L E F (n + j)
  store : ∀ n w, E.wr n w → n + w ≤ 281474976710656 ∧ (∀ A : Addr, A.toNat = n → InRegions wr A w) ∧
    ∀ j, j < w → ¬ Hid L E F (n + j) ∧ ¬ (F + L.p ≤ n + j ∧ n + j < F + L.p + L.na)
  rarg : ⟨BitVec.ofNat 64 (F + L.p), L.na⟩ ∈ rd
  rres : ⟨BitVec.ofNat 64 (F + L.p + L.na), L.nr⟩ ∈ wr
  rfr : 0 < L.q → ⟨BitVec.ofNat 64 F, L.q⟩ ∈ wr
  rtab : ∀ k, 0 < E.len k → ⟨BitVec.ofNat 64 (E.base k), E.size k * E.len k⟩ ∈ wr
  rseq : 0 < E.nq → ⟨BitVec.ofNat 64 E.q, E.nq⟩ ∈ wr
  tu : Dj (E.base .t) (E.size .t * E.len .t) (E.base .u) (E.size .u * E.len .u)
  tf : ∀ k, Dj (E.base k) (E.size k * E.len k) F (L.p + L.na + L.nr)
  tq : 0 < E.nq → ∀ k, Dj (E.base k) (E.size k * E.len k) E.q E.nq
  qf : 0 < E.nq → Dj E.q E.nq F (L.p + L.na + L.nr)

variable {L : Layout A} {E : Env A} {F : Nat} {rd wr : List Region} {m : Nat → VG.Byte} {s s' : St}

theorem Fx.cell (X : Fx L E F rd wr) {k h} (o : h < E.len k) : E.size k * h + E.size k ≤ E.size k * E.len k := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ o
theorem Fx.cells (X : Fx L E F rd wr) {k i h} (n : i ≠ h) : Dj (E.size k * i) (E.size k) (E.size k * h) (E.size k) := by
  rcases X.size k with w | w <;> rw [w] <;> dsimp only [Dj] <;> omega

/-- What is hidden is in a region of `wr`, or is what a function that this one calls uses. -/
theorem Fx.shown (X : Fx L E F rd wr) {x : Addr} (h : ∀ r ∈ wr, ¬ r.Contains x 1) (g : ¬ (F - 2 * L.g - L.S ≤ x.toNat ∧ x.toNat < F - 2 * L.g)) :
    ¬ Hid L E F x.toNat := by
  have pq := X.l.pq; have top := X.top
  have N {a n : Nat} (w : 0 < n → ⟨BitVec.ofNat 64 a, n⟩ ∈ wr) (t : a + n < 9223372036854775808) (c : a ≤ x.toNat ∧ x.toNat < a + n) : False :=
    h _ (w (by omega)) (by simp only [Region.Contains]; bv_omega)
  have T (k : Tb) := N (a := E.base k) (n := E.size k * E.len k) (fun p => X.rtab k (Nat.pos_of_ne_zero fun e => by rw [e] at p; exact Nat.lt_irrefl 0 p)) (X.thi k)
  unfold Hid
  rintro (c | c | c | c | c | c)
  · exact N X.rfr (by omega) c
  · exact N (fun _ => X.rres) (by omega) c
  · exact T .t c
  · exact T .u c
  · exact N X.rseq X.qhi c
  · exact g c

/-- What `Mr` sees of a state. -/
structure Same (L : Layout A) (s s' : St) : Prop where
  m : s'.m = s.m
  sl : ∀ n, L.slot n ≠ none → s'.get n = s.get n
  tab : ∀ k, s'.tab k = s.tab k
  q : s'.q = s.q
  out : ∀ r, s'.out r = s.out r
theorem Mr.same (h : Mr L E F m s) (e : Same L s s') : Mr L E F m s' :=
  ⟨by rw [e.m]; exact h.o, fun n k hk => by rw [e.sl n (by rw [hk]; exact nofun)]; exact h.sl n k hk, fun k => by rw [e.tab k]; exact h.tab k,
    by rw [e.q]; exact h.q, h.arg, fun r => by rw [e.out r]; exact h.out r⟩
/-- What a new number leaves as it was. -/
theorem set_keeps (s : St) (d : N) (n : Nat) : (s.set d n).m = s.m ∧ (∀ k, (s.set d n).tab k = s.tab k) ∧ (s.set d n).q = s.q ∧ (∀ r, (s.set d n).out r = s.out r) ∧
    (∀ x, (s.set d n).getx x = s.getx x) ∧ (s.set d n).zf = s.zf ∧ (s.set d n).cf = s.cf ∧ (s.set d n).lt = s.lt := by
  cases d <;> exact ⟨rfl, fun k => by cases k <;> rfl, rfl, fun r => by cases r <;> rfl, fun x => by cases x <;> rfl, rfl, rfl, rfl⟩
theorem same_set {d : N} (h : L.slot d = none) (n : Nat) : Same L s (s.set d n) := by
  obtain ⟨a, b, c, d', _⟩ := set_keeps s d n
  exact ⟨a, fun k hk => by rw [St.get_set, ite_eq_right (fun e : k = d => hk (by rw [e]; exact h))], b, c, d'⟩
theorem get_fl (a b c) (r : N) : (s.fl a b c).get r = s.get r := by cases r <;> rfl
theorem same_fl (a b c) : Same L s (s.fl a b c) :=
  ⟨rfl, fun _ _ => get_fl .., fun k => by cases k <;> rfl, rfl, fun r => by cases r <;> rfl⟩
theorem setx_keeps (s : St) (d : V) (f) : (∀ r, (s.setx d f).get r = s.get r) ∧ (s.setx d f).zf = s.zf ∧ (s.setx d f).cf = s.cf ∧ (s.setx d f).lt = s.lt := by
  cases d <;> exact ⟨fun r => by cases r <;> rfl, rfl, rfl, rfl⟩
theorem same_setx (d : V) (f) : Same L s (s.setx d f) :=
  ⟨by cases d <;> rfl, fun _ _ => (setx_keeps s d f).1 _, fun k => by cases d <;> cases k <;> rfl, by cases d <;> rfl, fun r => by cases d <;> cases r <;> rfl⟩

/-- Memories that agree below 2^64 are the same to `Mr`. -/
theorem Mr.congr (X : Fx L E F rd wr) {m' : Nat → VG.Byte} (h : Mr L E F m s) (e : ∀ a, a < 18446744073709551616 → m' a = m a) : Mr L E F m' s := by
  have := X.l.pq; have := X.top; have := X.qhi
  have G : ∀ {a n x}, a + n ≤ 18446744073709551616 → le m a n = x → le m' a n = x := fun h r => (le_congr fun j hj => e _ (by omega)).trans r
  refine ⟨fun a h1 h2 => (e a h1).trans (h.o a h1 h2), fun n k hk => ?_, fun k i hi => ?_, fun i hi => ?_, fun a => ?_, fun r hr => ?_⟩
  · have := X.l.slot n k hk; exact G (by omega) (h.sl n k hk)
  · have := X.thi k; have := X.cell hi; exact G (by omega) (h.tab k i hi)
  · exact G (by omega) (h.q i hi)
  · have := X.l.off a; exact G (by omega) (h.arg a)
  · exact G (by omega) (h.out r hr)

/-! ### Stores -/
/-- Where `E` lets the function store. -/
theorem Mr.dst (X : Fx L E F rd wr) (h : Mr L E F m s) {n w f} (hi : E.wr n w) : Mr L E F (put m n w f) { s with m := put s.m n w f } := by
  have ⟨_, _, hn⟩ := X.store n w hi
  have := X.l.pq
  have key : ∀ {b k x}, (∀ j, j < k → Hid L E F (b + j) ∨ (F + L.p ≤ b + j ∧ b + j < F + L.p + L.na)) → le m b k = x → le (put m n w f) b k = x := by
    intro b k x hj r
    refine (le_congr fun j hj' => ?_).trans r
    simp only [put]; rw [ite_eq_right]
    intro c; have := hn (b + j - n) (by omega); rw [show n + (b + j - n) = b + j by omega] at this
    exact (hj j hj').elim this.1 this.2
  refine ⟨fun a h1 h2 => ?_, fun d k hk => ?_, fun k i hi => ?_, fun i hi => ?_, fun a => ?_, fun r hr => ?_⟩
  · dsimp only [put]; split <;> first | rfl | exact h.o a h1 h2
  · have := X.l.slot d k hk
    exact key (fun j hj => by unfold Hid; omega) ((h.sl d k hk).trans (by cases d <;> rfl))
  · have := X.cell hi
    exact key (fun j hj => by cases k <;> unfold Hid <;> omega) ((h.tab k i hi).trans (by cases k <;> rfl))
  · exact key (fun j hj => by unfold Hid; omega) (h.q i hi)
  · have := X.l.off a; exact key (fun j hj => by omega) (h.arg a)
  · exact key (fun j hj => by unfold Hid; omega) ((h.out r hr).trans (by cases r <;> rfl))

/-- Of `w` bytes at `n`, all hidden: what is not at `n` stays. -/
theorem Mr.store (X : Fx L E F rd wr) (h : Mr L E F m s) {n w f} (hi : ∀ j, j < w → Hid L E F (n + j)) (h0 : s'.m = s.m)
    (h1 : ∀ d k, L.slot d = some k → le (put m n w f) (F + k) 8 = s'.get d)
    (h2 : ∀ k i, i < E.len k → le (put m n w f) (E.base k + E.size k * i) (E.size k) = s'.tab k i)
    (h3 : ∀ i, 4 * i + 4 ≤ E.nq → le (put m n w f) (E.q + 4 * i) 4 = s'.q i)
    (h4 : Dj n w (F + L.p) L.na)
    (h5 : ∀ r : Out, r.pos + 8 ≤ L.nr → le (put m n w f) (F + L.p + L.na + r.pos) 8 = s'.out r) : Mr L E F (put m n w f) s' :=
  ⟨fun a a1 a2 => by
    simp only [put]; rw [ite_eq_right]; · rw [h0]; exact h.o a a1 a2
    intro c; have := hi (a - n) (by omega); rw [show n + (a - n) = a by omega] at this; exact a2 this,
   h1, h2, h3, fun a => by have := X.l.off a; rw [le_put_ne (by omega)]; exact h.arg a, h5⟩

theorem Mr.slot (X : Fx L E F rd wr) (h : Mr L E F m s) {d k} (hk : L.slot d = some k) {n : Nat} (hn : n < 18446744073709551616) :
    Mr L E F (put m (F + k) 8 (byteOf n)) (s.set d n) := by
  have a := X.l.slot d k hk; have := X.l.pq
  obtain ⟨q1, q2, q3, q4, _⟩ := set_keeps s d n
  refine h.store X (fun j hj => by unfold Hid; omega) q1 (fun l i hl => ?_) (fun l i hi => ?_) (fun i hi => ?_) (by omega) (fun r hr => ?_)
  · rw [St.get_set]; split
    · next e => subst e; rw [hk] at hl; cases hl; rw [le_put_same, Nat.mod_eq_of_lt (by omega)]
    · next e => have := X.l.ne _ _ _ _ hl hk e; rw [le_put_ne (by omega)]; exact h.sl l i hl
  · have := X.tf l; have := X.cell hi; rw [le_put_ne (by omega), q2]; exact h.tab l i hi
  · have := X.qf (by omega); rw [le_put_ne (by omega), q3]; exact h.q i hi
  · rw [le_put_ne (by omega), q4]; exact h.out r hr

theorem Mr.tput (X : Fx L E F rd wr) (h : Mr L E F m s) {k : Tb} {i n : Nat} (hk : i < E.len k) :
    Mr L E F (put m (E.base k + E.size k * i) (E.size k) (byteOf n)) (s.setTab k (upd (s.tab k) i (n % 256 ^ E.size k))) := by
  have := X.l.pq; have := X.cell hk; have := X.tf k; have := X.tu
  refine h.store X (fun j hj => by cases k <;> unfold Hid <;> omega) (by cases k <;> rfl) (fun l j hl => ?_) (fun l j hj => ?_) (fun j hj => ?_) (by omega)
    (fun r hr => ?_)
  · have := X.l.slot l j hl; rw [le_put_ne (by omega)]; exact (h.sl l j hl).trans (by cases k <;> cases l <;> rfl)
  · have := X.cell hj
    by_cases e : l = k
    · subst e
      have : (s.setTab l (upd (s.tab l) i (n % 256 ^ E.size l))).tab l = upd (s.tab l) i (n % 256 ^ E.size l) := by cases l <;> rfl
      rw [this]; unfold upd; split
      · next e => subst e; rw [le_put_same]
      · next e => have := X.cells (k := l) e; rw [le_put_ne (by omega)]; exact h.tab l j hj
    · have : (s.setTab k (upd (s.tab k) i (n % 256 ^ E.size k))).tab l = s.tab l := by cases l <;> cases k <;> first | rfl | exact absurd rfl e
      rw [this, le_put_ne (by cases l <;> cases k <;> first | exact absurd rfl e | omega)]; exact h.tab l j hj
  · have := X.tq (by omega) k; rw [le_put_ne (by omega)]; exact (h.q j hj).trans (by cases k <;> rfl)
  · rw [le_put_ne (by omega)]; exact (h.out r hr).trans (by cases k <;> cases r <;> rfl)

theorem Mr.qput (X : Fx L E F rd wr) (h : Mr L E F m s) {i n : Nat} (hk : 4 * i + 4 ≤ E.nq) :
    Mr L E F (put m (E.q + 4 * i) 4 (byteOf n)) { s with q := upd s.q i (n % 4294967296) } := by
  have := X.l.pq; have q := X.qf (by omega)
  refine h.store X (fun j hj => by unfold Hid; omega) rfl (fun l j hl => ?_) (fun l j hj => ?_) (fun j hj => ?_) (by omega) (fun r hr => ?_)
  · have := X.l.slot l j hl; rw [le_put_ne (by omega)]; exact (h.sl l j hl).trans (by cases l <;> rfl)
  · have := X.cell hj; have := X.tq (by omega) l; rw [le_put_ne (by omega)]; exact (h.tab l j hj).trans (by cases l <;> rfl)
  · dsimp only [upd]; split
    · next e => subst e; rw [le_put_same]
    · rw [le_put_ne (by omega)]; exact h.q j hj
  · rw [le_put_ne (by omega)]; exact (h.out r hr).trans (by cases r <;> rfl)

theorem Mr.res (X : Fx L E F rd wr) (h : Mr L E F m s) {r : Out} (hr : r.pos + 8 ≤ L.nr) {n : Nat} (hn : n < 18446744073709551616) :
    Mr L E F (put m (F + L.p + L.na + r.pos) 8 (byteOf n)) (s.setOut r n) := by
  have := X.l.pq
  refine h.store X (fun j hj => by unfold Hid; omega) (by cases r <;> rfl) (fun l j hl => ?_) (fun l j hj => ?_) (fun j hj => ?_) (by omega) (fun o ho => ?_)
  · have := X.l.slot l j hl; rw [le_put_ne (by omega)]; exact (h.sl l j hl).trans (by cases r <;> cases l <;> rfl)
  · have := X.cell hj; have := X.tf l; rw [le_put_ne (by omega)]; exact (h.tab l j hj).trans (by cases r <;> cases l <;> rfl)
  · have := X.qf (by omega); rw [le_put_ne (by omega)]; exact (h.q j hj).trans (by cases r <;> rfl)
  · by_cases e : o = r
    · subst e; rw [le_put_same, Nat.mod_eq_of_lt (by omega)]; cases o <;> rfl
    · have := Out.pos_ne e; rw [le_put_ne (by omega), h.out o ho]; cases o <;> cases r <;> first | rfl | exact absurd rfl e

/-- The machine's state for a memory, and registers that hold `g` and `x`. -/
def absSt (L : Layout A) (E : Env A) (F : Nat) (g : N → Nat) (x : V → Nat → VG.Byte) (m : Nat → VG.Byte) : St :=
  let n (r : N) : Nat := match L.slot r with | some k => le m (F + k) 8 | none => g r
  let o (r : Out) : Nat := le m (F + L.p + L.na + r.pos) 8
  { ax := n .ax, bx := n .bx, cx := n .cx, dx := n .dx, si := n .si, di := n .di, r8 := n .r8, r9 := n .r9, r10 := n .r10, r11 := n .r11,
    r12 := n .r12, r13 := n .r13, r14 := n .r14, r4 := n .r4, one := n .one, ptr := n .ptr, end_ := n .end_, sn := n .sn, anc := n .anc,
    off := n .off, mb := n .mb, ll := n .ll, stop := n .stop, pos := n .pos, mx := n .mx, best := n .best, back := n .back,
    mto := n .mto, mfrom := n .mfrom, mlen := n .mlen, k0 := n .k0, k1 := n .k1, k2 := n .k2, k3 := n .k3, k4 := n .k4, k5 := n .k5, k6 := n .k6, k7 := n .k7, tail := n .tail,
    x0 := x .x0, x1 := x .x1, x2 := x .x2, x3 := x .x3, o0 := o .o0, o1 := o .o1, o2 := o .o2, zf := none, cf := none, lt := none, m := m,
    t := fun h => le m (E.base .t + E.size .t * h) (E.size .t), u := fun h => le m (E.base .u + E.size .u * h) (E.size .u),
    q := fun h => le m (E.q + 4 * h) 4 }
theorem abs_get {g x} (r : N) : (absSt L E F g x m).get r = match L.slot r with | some k => le m (F + k) 8 | none => g r := by cases r <;> rfl
theorem abs_mr {g x} (arg : ∀ a, le m (F + L.p + L.off a) 8 = E.arg a) : Mr L E F m (absSt L E F g x m) :=
  ⟨fun _ _ _ => rfl, fun n k hk => by rw [abs_get, hk], fun k h _ => by cases k <;> rfl, fun _ _ => rfl, arg, fun r _ => by cases r <;> rfl⟩
/-! ### Calls of `memmove` -/
/-- Where a function that calls it has its slots: the arguments first, as Go's ABI says, and above them what is kept. -/
structure Layout.Calls (L : Layout A) : Prop where
  to : L.slot .mto = some 0
  from_ : L.slot .mfrom = some 8
  len : L.slot .mlen = some 16
  kept : ∀ n ∈ [N.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7], ∃ k, L.slot n = some k ∧ 24 ≤ k
/-- `Contract.lean`'s rule for a call gives the machine's. `g` and `x` are what the registers hold after it. -/
theorem Mr.call (X : Fx L E F rd wr) (cl : L.Calls) {v : Call} (h : Mr L E F (mm v.mem) s) (hr : v.rd = rd) (hw : v.wr = wr) (sp : v.sp.toNat + L.g = F)
    (gap : v.gap = L.g) (o1 : E.wr s.mto s.mlen) (o2 : E.rd s.mfrom s.mlen) :
    v.MoveOk ∧ ∀ t : Call, v.Moved L.S t → ∀ (g : N → Nat) (x : V → Nat → VG.Byte), ∃ s', Moved s s' ∧ Mr L E F (mm t.mem) s' ∧
      (∀ n, L.slot n = none → s'.get n = g n) ∧ (∀ d, s'.getx d = x d) ∧ s'.zf = none ∧ s'.cf = none ∧ s'.lt = none := by
  have pq := X.l.pq; have top := X.top; have q3 := X.l.slot _ _ cl.len
  have ar {n k} (e : L.slot n = some k) (hk : k ≤ 16) : (v.arg k).toNat = s.get n :=
    (rw64 (n := F + k) (by rw [gap]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (h.sl n k e)
  have r0 : _ = s.mto := ar cl.to (by omega)
  have r8 : _ = s.mfrom := ar cl.from_ (by omega)
  have r16 : _ = s.mlen := ar cl.len (by omega)
  obtain ⟨b1, p1, n1⟩ := X.store _ _ o1; obtain ⟨b2, p2, n2⟩ := X.load _ _ o2
  refine ⟨⟨by rw [hw, r16]; exact p1 _ r0, by rw [hr, hw, r16]; exact p2 _ r8⟩, fun t ht g x => ?_⟩
  have tm := ht.mem; rw [r16] at tm; simp only [Call.Below, gap] at tm
  generalize v.arg 0 = D at *; generalize v.arg 8 = B at *
  have key : ∀ b, b < 18446744073709551616 → ¬ (F - 2 * L.g - L.S ≤ b ∧ b < F - 2 * L.g) → ¬ (F ≤ b ∧ b < F + 24) →
      mm t.mem b = if s.mto ≤ b ∧ b < s.mto + s.mlen then mm v.mem (s.mfrom + (b - s.mto)) else mm v.mem b := fun b h1 h2 h3 => by
    have q : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
    refine (tm _ (by rw [q]; omega) (by rw [q]; omega)).trans ?_
    by_cases c : s.mto ≤ b ∧ b < s.mto + s.mlen
    · rw [ite_eq_left (by bv_omega), ite_eq_left c]; unfold mm; congr 1; bv_omega
    · rw [ite_eq_right (by bv_omega), ite_eq_right c]; rfl
  -- The rest of the frame, and the arguments, are not where it stores.
  have keep : ∀ b, F + 24 ≤ b → (b < F + L.q ∨ (F + L.p ≤ b ∧ b < F + L.p + L.na)) → mm t.mem b = mm v.mem b := fun b h1 h2 => by
    rw [key b (by omega) (by omega) (by omega), ite_eq_right]
    intro c; have := n1 (b - s.mto) (by omega); rw [show s.mto + (b - s.mto) = b by omega] at this
    exact h2.elim (fun h2 => this.1 (.inl (by omega))) this.2
  have arg : ∀ a, le (mm t.mem) (F + L.p + L.off a) 8 = E.arg a := fun a => by
    have := X.l.off a; exact (le_congr fun j hj => keep _ (by omega) (.inr (by omega))).trans (h.arg a)
  have base : Mr L E F (mm t.mem) (absSt L E F g x (mm t.mem)) := abs_mr arg
  have kk : ∀ n ∈ [N.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7], (absSt L E F g x (mm t.mem)).get n = s.get n := fun n hn => by
    obtain ⟨k, hk, h24⟩ := cl.kept n hn; have := X.l.slot n k hk
    rw [← base.sl n k hk]; exact (le_congr fun j hj => keep _ (by omega) (.inl (by omega))).trans (h.sl n k hk)
  refine ⟨{ absSt L E F g x (mm t.mem) with m := fun i => if s.mto ≤ i ∧ i < s.mto + s.mlen then s.m (s.mfrom + (i - s.mto)) else s.m i },
    ⟨rfl, kk .k0 (by simp), kk .k1 (by simp), kk .k2 (by simp), kk .k3 (by simp), kk .k4 (by simp), kk .k5 (by simp), kk .k6 (by simp), kk .k7 (by simp)⟩,
    ⟨fun a h1 h2 => ?_, fun n k hk => (base.sl n k hk).trans (by cases n <;> rfl), fun k i hi => (base.tab k i hi).trans (by cases k <;> rfl), base.q, base.arg,
      fun r hr => (base.out r hr).trans (by cases r <;> rfl)⟩,
    fun n hn => ?_, fun d => by cases d <;> rfl, rfl, rfl, rfl⟩
  · rw [key a h1 (fun c => h2 (by unfold Hid; omega)) (fun c => h2 (.inl (by omega)))]; dsimp only; split
    · next c => have := n2 (a - s.mto) (by omega); exact h.o _ (by omega) this
    · exact h.o a h1 h2
  · refine Eq.trans (by cases n <;> rfl) ((abs_get (L := L) (E := E) (F := F) (m := mm t.mem) (g := g) (x := x) n).trans ?_); rw [hn]
end Lz4
