import Lz4.Mem
import Lz4.Spec.Go
/-! From the contracts of `Contract.lean`, about memory, to those of `Spec/Go.lean`, about Go's values. -/
namespace Lz4
open VG (Mem Addr Region)

theorem toInt_nat {x : BitVec 64} (h : 0 ≤ x.toInt) : x.toInt = x.toNat := by rw [BitVec.toInt_eq_toNat_cond] at *; split at * <;> omega
theorem nat_toInt {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x.toInt = x.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem word_self (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by simp

/-- `n` numbers of `w` bytes each from `a`. -/
def nums (w : Nat) (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m.read (a + BitVec.ofNat 64 (w * i)) w).toNat
theorem nums_length {w m a n} : (nums w m a n).length = n := by simp [nums]
theorem nums_getD {w m a n i} (h : i < n) : (nums w m a n).getD i 0 = (m.read (a + BitVec.ofNat 64 (w * i)) w).toNat := by
  simp [nums, List.getD_eq_getElem?_getD, h]
theorem bytes_take {m a n k} (h : k ≤ n) : (bytes m a n).take k = bytes m a k := by
  simp [bytes, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- The code's own part of the stack is between SP and FP. -/
def Call.Frame (v : Call) : Prop := ∀ r ∈ v.frame, v.sp.toNat ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ v.sp.toNat + v.up

/-- What is apart from all that the code may write stays as it was. -/
theorem Call.Keeps.same {S v t} (k : Call.Keeps S v t) {a : Addr} {n : Nat} (hn : a.toNat + n < 2 ^ 63)
    (w : ∀ r ∈ v.wr, ∀ x : Addr, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → ¬ r.Contains x 1)
    (b : ∀ x : Addr, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → ¬ v.Below S x) : bytes t.mem a n = bytes v.mem a n := by
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
  exact k.mem _ (fun r hr => w r hr _ (by omega) (by omega)) (b _ (by omega) (by omega))
theorem contains_iff {a : Addr} {n : Nat} (h : a.toNat + n < 2 ^ 63) {x : Addr} :
    Region.Contains ⟨a, n⟩ x 1 ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  simp only [Region.Contains]; constructor <;> intro <;> bv_omega

theorem disj_symm {a b : Region} (h : a.Disjoint b) : b.Disjoint a := fun x p q => h x q p
theorem disj_sub {a a' b : Region} (h : a.Disjoint b) (s : ∀ x, a'.Contains x 1 → a.Contains x 1) : a'.Disjoint b := fun x p => h x (s x p)

/-! ### `decodeBlock` -/
theorem decoded {S v t dst src dict dlen slen klen} (p : FPre S v dst src dict dlen slen klen) (f : v.Frame) (d : FDone S v t dst src dict dlen slen klen) :
    Block.Decoded (bytes v.mem dst dlen) (bytes v.mem src slen) (bytes v.mem dict klen)
      (bytes t.mem dst dlen) (bytes t.mem src slen) (bytes t.mem dict klen) (t.word 72).toInt := by
  have dhi := p.dhi; have sphi := p.sphi
  have same {a : Addr} {n : Nat} (hn : a.toNat + n < 2 ^ 48) (q : Region.Disjoint ⟨a, n⟩ ⟨dst, dlen⟩) (s : v.Apart S 80 ⟨a, n⟩) :
      bytes t.mem a n = bytes v.mem a n := by
    unfold Call.Apart at s
    refine d.keeps.same (by omega) (fun r hr x h1 h2 h => ?_) (fun x h1 h2 h => by unfold Call.Below at h; dsimp only at s; omega)
    rw [p.wr] at hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (rfl | hr) | rfl
    · exact q x ((contains_iff (by omega)).2 ⟨h1, h2⟩) h
    · have := f r hr; rw [show r = ⟨r.base, r.len⟩ from rfl, contains_iff (by omega)] at h; dsimp only at s; omega
    · have e := fp_at (v := v) (off := 72) (by omega); rw [contains_iff (by omega)] at h; dsimp only at s; omega
  refine ⟨same p.shi p.apartS p.stkS, same p.khi p.apartK p.stkK, by rw [bytes_length, bytes_length], ?_⟩
  have r := d.result
  rw [bytes_length]
  generalize Block.decode _ _ _ = o at r
  cases o with
  | none => dsimp only at r ⊢; rw [r]; decide
  | some out =>
    dsimp only at r ⊢
    exact ⟨by rw [r.1, nat_toInt] <;> rw [BitVec.toNat_ofNat] <;> omega, r.2.1, by rw [bytes_take r.2.1]; exact r.2.2⟩

/-! ### `compressBlockChunk` -/
namespace Enc
/-- They are in memory. -/
def vars (m : Mem) (dst src tab use : Addr) (dlen slen : Nat) : Vars :=
  ⟨bytes m dst dlen, bytes m src slen, nums 2 m tab 65536, if use = 0 then none else some (nums 4 m use 2048)⟩

theorem Inv.congr {src cap s s'} (h : Inv src cap s) (o : s'.out = s.out) (i : s'.si = s.si) (a : s'.anchor = s.anchor)
    (t : ∀ h, h < 65536 → s'.t.pos h = s.t.pos h ∧ s'.t.used h = s.t.used h) : Inv src cap s' :=
  ⟨by rw [o, a]; exact h.seqs, by rw [o]; exact h.fits, by rw [a, i]; exact h.anchor,
    fun k hk u => by rw [(t k hk).1, i]; exact h.table k hk ((t k hk).2 ▸ u)⟩
theorem vars_state {m dst src tab use dlen slen si di anchor} (h : di ≤ dlen) :
    let s := stOf m dst tab use si di anchor; let s' := (vars m dst src tab use dlen slen).state si di anchor
    s'.out = s.out ∧ ∀ h, h < 65536 → s'.t.pos h = s.t.pos h ∧ s'.t.used h = s.t.used h := by
  refine ⟨bytes_take h, fun h hh => ⟨?_, ?_⟩⟩
  · simp only [vars, Vars.state, stOf]; rw [nums_getD hh]; simp [Mem.readW]
  · by_cases z : use = 0
    · simp [vars, Vars.state, stOf, z]
    · simp only [vars, Vars.state, stOf, z, ite_false, decide_false, Bool.false_or]; rw [nums_getD (by omega)]; simp [Mem.readW]

variable {v t : Call} {dst src tab use : Addr} {dlen slen : Nat}
/-- **Trusted**: `EAt` in terms of Go's objects, which are apart: `dst`, `src`, the stack in use, and a `Compressor` at `c`. It has `table` at 0
and `inUse` at 131072, and `use` is that `inUse` or nil. -/
structure Vars.At (v : Call) (dst src c use : Addr) (dlen slen : Nat) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨v.fp 0, 96⟩]
  wr : v.wr = [⟨dst, dlen⟩, ⟨c, 131072⟩, ⟨use, useLen use⟩] ++ v.frame ++ [⟨v.fp 96, 24⟩]
  args : v.word 0 = dst ∧ v.word 8 = BitVec.ofNat 64 dlen ∧ v.word 24 = src ∧ v.word 32 = BitVec.ofNat 64 slen ∧ v.word 48 = c ∧ v.word 56 = use
  use : use = 0 ∨ use = c + 131072
  /-- User addresses. -/
  low : dst.toNat + dlen < 2 ^ 48 ∧ src.toNat + slen < 2 ^ 48 ∧ c.toNat + 139264 < 2 ^ 63 ∧ v.sp.toNat + v.up + 120 < 2 ^ 63
  apart : [⟨src, slen⟩, ⟨dst, dlen⟩, ⟨c, 139264⟩, ⟨v.sp, v.up + 120⟩].Pairwise Region.Disjoint

theorem Vars.At.eat {c : Addr} (h : Vars.At v dst src c use dlen slen) : EAt v dst src c use dlen slen := by
  obtain ⟨rd, wr, ⟨a0, a8, a24, a32, a48, a56⟩, hu, ⟨dhi, shi, chi, sphi⟩, ap⟩ := h
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at ap
  obtain ⟨⟨sd, sc, ss⟩, ⟨dc, ds⟩, cs⟩ := ap
  have cu : use = 0 ∧ useLen use = 0 ∨ use.toNat = c.toNat + 131072 ∧ useLen use = 8192 := by
    rcases hu with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · have e : (c + 131072).toNat = c.toNat + 131072 := by bv_omega
      exact .inr ⟨e, ite_eq_right fun z => by rw [z] at e; have : (0 : Addr).toNat = 0 := rfl; omega⟩
  have uhi : use.toNat + useLen use < 2 ^ 63 := by rcases cu with ⟨rfl, z⟩ | ⟨a, b⟩ <;> first | (rw [z]; decide) | omega
  have T : ∀ x, Region.Contains ⟨c, 131072⟩ x 1 → Region.Contains ⟨c, 139264⟩ x 1 := fun x h => by
    rw [contains_iff (by omega)] at *; omega
  have U : ∀ x, Region.Contains ⟨use, useLen use⟩ x 1 → Region.Contains ⟨c, 139264⟩ x 1 := fun x h => by
    rw [contains_iff (by omega)] at *; rcases cu with ⟨_, z⟩ | ⟨a, b⟩ <;> omega
  exact ⟨rd, wr, a0, a8, a24, a32, a48, a56, dhi, shi, by omega, uhi, sphi, sd, disj_sub (disj_symm dc) T, disj_sub (disj_symm dc) U,
    disj_sub (disj_symm sc) T, disj_sub (disj_symm sc) U,
    fun x h h' => by rw [contains_iff (by omega)] at h h'; rcases cu with ⟨_, z⟩ | ⟨a, b⟩ <;> omega,
    disj_symm ds, disj_symm ss, disj_symm (disj_sub cs T), disj_symm (disj_sub cs U)⟩

/-- It can be met. -/
example : Vars.At ⟨fun a => match a.toNat - 65616 with | 1 => 0x80 | 8 => 32 | 25 => 0xa0 | 32 => 15 | 50 => 0x10 | 58 => 0x12 | _ => 0,
    [⟨40960, 15⟩, ⟨65616, 96⟩], [⟨32768, 32⟩, ⟨1048576, 131072⟩, ⟨1179648, 8192⟩, ⟨65712, 24⟩], 65536, 80, 0, [], []⟩ 32768 40960 1048576 1179648 32 15 := by
  constructor <;> first
    | rfl
    | decide
    | (simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Region.Disjoint, Region.Contains]
       refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, .nil⟩ <;> intros <;> first | contradiction | bv_omega)

theorem Vars.Ok.pre (e : EAt v dst src tab use dlen slen)
    (ok : (vars v.mem dst src tab use dlen slen).Ok (v.word 64).toInt (v.word 80).toInt (v.word 88).toInt)
    (lt : (v.word 64).toInt < (v.word 72).toInt) (stop : (v.word 72).toInt + 14 ≤ slen) :
    EPre v dst src tab use dlen slen (v.word 64).toNat (v.word 72).toNat (v.word 80).toNat (v.word 88).toNat := by
  obtain ⟨inv, s0, d0, a0, dl, _, _⟩ := ok
  have s := toInt_nat s0; have d := toInt_nat d0; have a := toInt_nat a0; have p := toInt_nat (x := v.word 72) (by omega)
  simp only [vars, bytes_length] at inv dl
  rw [s, d, a] at inv
  have q := vars_state (m := v.mem) (dst := dst) (src := src) (tab := tab) (use := use) (dlen := dlen) (slen := slen)
    (si := (v.word 64).toNat) (di := (v.word 80).toNat) (anchor := (v.word 88).toNat) (by omega)
  exact ⟨e, word_self _, word_self _, word_self _, word_self _,
    inv.congr q.1.symm rfl rfl fun h hh => ⟨(q.2 h hh).1.symm, (q.2 h hh).2.symm⟩, by omega, by omega⟩

theorem vars_chunk (a : EAt v dst src tab use dlen slen)
    (ok : (vars v.mem dst src tab use dlen slen).Ok (v.word 64).toInt (v.word 80).toInt (v.word 88).toInt)
    (lt : (v.word 64).toInt < (v.word 72).toInt) (stop : (v.word 72).toInt + 14 ≤ slen) (f : v.Frame) (d : EDone v t dst src tab use dlen slen (v.word 72).toNat) :
    (vars v.mem dst src tab use dlen slen).Chunk (vars t.mem dst src tab use dlen slen)
      (v.word 72).toInt (t.word 96).toInt (t.word 104).toInt (t.word 112).toInt := by
  have e := ok.pre a lt stop
  rw [toInt_nat (x := v.word 72) (by have := ok.si0; omega)]
  have dhi := e.dhi; have shi := e.shi; have sphi := e.sphi
  have same : bytes t.mem src slen = bytes v.mem src slen := by
    refine d.keeps.same (by omega) (fun r hr x h1 h2 h => ?_) (fun x _ _ h => by unfold Call.Below at h; omega)
    have hx : Region.Contains ⟨src, slen⟩ x 1 := (contains_iff (by omega)).2 ⟨h1, h2⟩
    have stk (h : v.sp.toNat ≤ x.toNat ∧ x.toNat < v.sp.toNat + v.up + 120) : False := e.ks x ((contains_iff (by omega)).2 (by omega)) hx
    rw [e.wr] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl) | hr) | rfl
    · exact e.ds x hx h
    · exact e.st x h hx
    · exact e.su x h hx
    · have := f r hr; rw [show r = ⟨r.base, r.len⟩ from rfl, contains_iff (by omega)] at h; exact stk (by omega)
    · have q := fp_at (v := v) (off := 96) (by omega); rw [contains_iff (by omega)] at h; exact stk (by omega)
  refine ⟨same, by simp only [vars, bytes_length], by simp only [vars, nums_length], by simp only [vars]; split <;> simp only [Option.map_none, Option.map_some, nums_length], fun n => ?_, fun n => ?_⟩
  · have r := d.result
    simp only [vars, bytes_length]
    by_cases c : t.word 104 = -1
    · simpa only [resOf, c, ite_true] using r
    · simp only [resOf, c, ite_false] at r
      have := r.1.fits; simp only [stOf, bytes_length] at this; rw [nat_toInt (by omega)] at n; omega
  · have r := d.result
    have c : t.word 104 ≠ -1 := fun c => by rw [c] at n; exact absurd n (by decide)
    simp only [resOf, c, ite_false] at r
    obtain ⟨i, r1, r2⟩ := r
    have h1 := i.fits; have h2 := i.anchor; simp only [stOf, bytes_length] at h1 h2 r1 r2
    have q := vars_state (m := t.mem) (dst := dst) (src := src) (tab := tab) (use := use) (dlen := dlen) (slen := slen)
      (si := (t.word 96).toNat) (di := (t.word 104).toNat) (anchor := (t.word 112).toNat) h1
    rw [nat_toInt (x := t.word 96) (by omega), nat_toInt (x := t.word 104) (by omega), nat_toInt (x := t.word 112) (by omega)]
    refine ⟨⟨?_, by omega, by omega, by omega, by simp only [vars, bytes_length]; omega, by simp only [vars, nums_length], fun u hu => ?_⟩, by omega, by simp only [vars, bytes_length]; omega⟩
    · simp only [Int.toNat_natCast]
      rw [show (vars t.mem dst src tab use dlen slen).src = _ from same, show (vars t.mem dst src tab use dlen slen).dst.length = dlen from bytes_length]
      exact i.congr q.1 rfl rfl q.2
    · simp only [vars, Option.mem_def] at hu; split at hu
      · cases hu
      · rw [← Option.some.inj hu, nums_length]
end Enc

/-! ### `hcNext16` and `hcNext32` -/
namespace Hc
/-- They are in memory. -/
def vars (w : Nat) (m : Mem) (src hash chain seqs : Addr) (slen room : Nat) : Vars :=
  ⟨bytes m src slen, nums w m hash 65536, nums w m chain 65536, seqsOf m seqs room⟩

theorem seqsOf_length {m seqs k} : (seqsOf m seqs k).length = k := by simp [seqsOf]
theorem seqsOf_take {m seqs n k} (h : k ≤ n) : (seqsOf m seqs n).take k = seqsOf m seqs k := by
  simp [seqsOf, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem vars_tabs {w m src hash chain seqs slen room S a} :
    (vars w m src hash chain seqs slen room).tabs.Ok S a ↔ (tabsOf w m hash chain).Ok S a := by
  have h1 : ∀ i, i < 65536 → (vars w m src hash chain seqs slen room).tabs.hash i = (tabsOf w m hash chain).hash i := fun i h => by
    simp only [Vars.tabs, vars, tabsOf]; rw [nums_getD h]
  have h2 : ∀ i, i < 65536 → (vars w m src hash chain seqs slen room).tabs.chain i = (tabsOf w m hash chain).chain i := fun i h => by
    simp only [Vars.tabs, vars, tabsOf]; rw [nums_getD h]
  revert h1 h2; generalize (vars w m src hash chain seqs slen room).tabs = T; intro h1 h2
  constructor <;> intro o
  · exact ⟨o.lt, fun i h => h1 i h ▸ o.hash i h, fun p hp hl => h2 _ (Nat.mod_lt p (by decide)) ▸ o.chain p hp hl⟩
  · exact ⟨o.lt, fun i h => h1 i h ▸ o.hash i h, fun p hp hl => h2 _ (Nat.mod_lt p (by decide)) ▸ o.chain p hp hl⟩

theorem vars_hashed {l : List Byte} {w m src hash chain seqs slen room} :
    (vars w m src hash chain seqs slen room).tabs.Hashed l ↔ (tabsOf w m hash chain).Hashed l := by
  have e : ∀ i, i < 65536 → (vars w m src hash chain seqs slen room).tabs.hash i = (tabsOf w m hash chain).hash i := fun i h => by
    simp only [Vars.tabs, vars, tabsOf]; rw [nums_getD h]
  exact ⟨fun o i h => e i h ▸ o i h, fun o i h => (e i h).symm ▸ o i h⟩

variable {w : Nat} {v t : Call} {src hash chain seqs : Addr} {slen room : Nat}
/-- **Trusted**: `HAt` in terms of Go's objects, which are apart: `src`, `seqs`, the stack in use, and an `hcTables` at `h`. It has `hashTable` at 0
and `chainTable` right after it. -/
structure Vars.At (w : Nat) (v : Call) (src h seqs : Addr) (slen room : Nat) : Prop where
  rd : v.rd = [⟨src, slen⟩, ⟨v.fp 0, 88⟩]
  wr : v.wr = [⟨h, w * 65536⟩, ⟨h + BitVec.ofNat 64 (w * 65536), w * 65536⟩, ⟨seqs, 12 * room⟩] ++ v.frame ++ [⟨v.fp 88, 16⟩]
  args : v.word 0 = src ∧ v.word 8 = h ∧ v.word 16 = h + BitVec.ofNat 64 (w * 65536) ∧ v.word 24 = seqs
  /-- User addresses. -/
  low : src.toNat + slen < 2 ^ 48 ∧ h.toNat + 2 * (w * 65536) < 2 ^ 63 ∧ seqs.toNat + 12 * room < 2 ^ 63 ∧ v.sp.toNat + v.up + 104 < 2 ^ 63
  apart : [⟨src, slen⟩, ⟨h, 2 * (w * 65536)⟩, ⟨seqs, 12 * room⟩, ⟨v.sp, v.up + 104⟩].Pairwise Region.Disjoint

theorem Vars.At.hat {h : Addr} (a : Vars.At w v src h seqs slen room) : HAt w v src h (h + BitVec.ofNat 64 (w * 65536)) seqs slen room := by
  obtain ⟨rd, wr, ⟨a0, a8, a16, a24⟩, ⟨shi, hhi, qhi, sphi⟩, ap⟩ := a
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at ap
  obtain ⟨⟨st, sq, ss⟩, ⟨tq, ts⟩, qs⟩ := ap
  have e : (h + BitVec.ofNat 64 (w * 65536)).toNat = h.toNat + w * 65536 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w * 65536 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have H : ∀ x, Region.Contains ⟨h, w * 65536⟩ x 1 → Region.Contains ⟨h, 2 * (w * 65536)⟩ x 1 := fun x h => by
    rw [contains_iff (by omega)] at *; omega
  have C : ∀ x, Region.Contains ⟨h + BitVec.ofNat 64 (w * 65536), w * 65536⟩ x 1 → Region.Contains ⟨h, 2 * (w * 65536)⟩ x 1 := fun x h => by
    rw [contains_iff (by omega)] at *; omega
  exact ⟨rd, wr, a0, a8, a16, a24, shi, by omega, by omega, qhi, sphi, disj_sub (disj_symm st) H, disj_sub (disj_symm st) C, disj_symm sq,
    fun x h h' => by rw [contains_iff (by omega)] at h h'; omega, disj_sub tq H, disj_sub tq C,
    disj_symm ss, disj_symm (disj_sub ts H), disj_symm (disj_sub ts C), disj_symm qs⟩

/-- It can be met. -/
example : Vars.At 2 ⟨fun a => match a.toNat - 65616 with | 1 => 0xa0 | 10 => 0x10 | 18 => 0x12 | 26 => 0x30 | _ => 0,
    [⟨40960, 15⟩, ⟨65616, 88⟩], [⟨1048576, 131072⟩, ⟨1179648, 131072⟩, ⟨3145728, 12⟩, ⟨65704, 16⟩], 65536, 80, 0, [], []⟩ 40960 1048576 3145728 15 1 := by
  constructor <;> first
    | rfl
    | decide
    | (simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Region.Disjoint, Region.Contains]
       refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, .nil⟩ <;> intros <;> first | contradiction | bv_omega)

theorem Vars.Ok.pre (e : HAt w v src hash chain seqs slen room)
    (ok : (vars w v.mem src hash chain seqs slen room).Ok w (v.word 32).toInt (v.word 40).toInt (v.word 48).toInt (v.word 56).toInt
      (v.word 64).toInt (v.word 72).toInt (v.word 80).toInt) :
    HPre w v src hash chain seqs slen (v.word 32).toNat (v.word 40).toNat (v.word 48).toNat (v.word 56).toNat (v.word 64).toNat (v.word 72).toNat room := by
  obtain ⟨max, sn, ⟨S, tabs⟩, s0, st, l0, lo, si, l3, l5, d1, rm, r1, r2⟩ := ok
  rw [vars_tabs] at tabs
  simp only [vars, bytes_length, seqsOf_length] at max sn l5 rm r1 r2
  have a := toInt_nat s0; have b := toInt_nat (x := v.word 40) (by omega); have c := toInt_nat l0; have d := toInt_nat (x := v.word 56) (by omega)
  have l := toInt_nat (x := v.word 64) (by omega); have p := toInt_nat (x := v.word 72) (by omega); have r := toInt_nat (x := v.word 80) (by omega)
  have p' := (v.word 72).toInt_lt
  exact ⟨e, word_self _, word_self _, word_self _, word_self _, word_self _, word_self _, by rw [word_self (v.word 80)]; congr 1; omega,
    max, by omega, ⟨S, by rwa [a] at tabs⟩, by omega, by omega, by omega, by omega, by omega, by omega, r1, fun h => r2 (by omega), by omega⟩

theorem vars_next (a : HAt w v src hash chain seqs slen room)
    (ok : (vars w v.mem src hash chain seqs slen room).Ok w (v.word 32).toInt (v.word 40).toInt (v.word 48).toInt (v.word 56).toInt
      (v.word 64).toInt (v.word 72).toInt (v.word 80).toInt) (f : v.Frame)
    (d : HDone w v t src hash chain seqs slen (v.word 40).toNat (v.word 48).toNat (v.word 56).toNat (v.word 64).toNat room) :
    (vars w v.mem src hash chain seqs slen room).Next (vars w t.mem src hash chain seqs slen room)
      (v.word 40).toInt (v.word 48).toInt (v.word 56).toInt (v.word 64).toInt (t.word 88).toInt (t.word 96).toInt := by
  have e := ok.pre a
  obtain ⟨_, _, _, _, _, l0, _, _, _, _⟩ := ok
  rw [toInt_nat (x := v.word 40) (by omega), toInt_nat l0, toInt_nat (x := v.word 56) (by omega), toInt_nat (x := v.word 64) (by omega)]
  have shi := e.shi; have sphi := e.sphi; have qhi := e.qhi; have sn' := e.sn'
  obtain ⟨⟨k, hk, o⟩, keeps⟩ := d
  have kr : k ≤ room := by have := o.size; rwa [seqsOf_length] at this
  have lt := o.lt; dsimp only at lt
  refine ⟨?_, by simp only [vars, nums_length], by simp only [vars, nums_length], by simp only [vars, seqsOf_length], by rw [nat_toInt] <;> omega, k, by simpa only [vars, seqsOf_length] using kr, ?_, ?_⟩
  · refine keeps.same (by omega) (fun r hr x h1 h2 h => ?_) (fun x _ _ h => by unfold Call.Below at h; omega)
    have hx : Region.Contains ⟨src, slen⟩ x 1 := (contains_iff (by omega)).2 ⟨h1, h2⟩
    have stk (h : v.sp.toNat ≤ x.toNat ∧ x.toNat < v.sp.toNat + v.up + 104) : False := e.ks x ((contains_iff (by omega)).2 (by omega)) hx
    rw [e.wr] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl) | hr) | rfl
    · exact e.hs x h hx
    · exact e.cs x h hx
    · exact e.qs x h hx
    · have := f r hr; rw [show r = ⟨r.base, r.len⟩ from rfl, contains_iff (by omega)] at h; exact stk (by omega)
    · have q := fp_at (v := v) (off := 88) (by omega); rw [contains_iff (by omega)] at h; exact stk (by omega)
  · have : (BitVec.ofNat 64 (12 * k)).toNat = 12 * k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hk, nat_toInt (by omega), this]; omega
  · rw [nat_toInt (x := t.word 96) (by omega)]
    simp only [Int.toNat_natCast]
    rw [show (vars w v.mem src hash chain seqs slen room).src = bytes v.mem src slen from rfl,
      show (vars w v.mem src hash chain seqs slen room).seqs.length = room from seqsOf_length,
      show (vars w t.mem src hash chain seqs slen room).seqs.take k = seqsOf t.mem seqs k from seqsOf_take kr]
    obtain ⟨h1, h2, h3, ⟨S, h4⟩, hh, h5, h6, h7⟩ := o
    exact ⟨h1, h2, h3, ⟨S, vars_tabs.2 h4⟩, fun q => vars_hashed.2 (hh (vars_hashed.1 q)), h5, h6, h7⟩
end Hc
end Lz4
