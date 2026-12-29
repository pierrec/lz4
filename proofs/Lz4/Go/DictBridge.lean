import Lz4.Go.HCBridge
/-! What the Go code that compresses with a dictionary does. The dictionary and then `src` are one list, as for `compressBlockHC`. -/
namespace DictGo
open Lz4.Enc Lz4.Block Bridge
open Fmt (b nib ext encSeq encLast)

/-- `x` is the 4 bytes of `a` at `p`. -/
def Word (a : Array UInt8) (p : Nat) (x : UInt32) : Prop := ∀ i, i < 4 → (a[p + i]!).toNat = x.toNat / 256 ^ i % 256
/-- `d[:n]` is `d0[:n0]` and then `l`. -/
def Wrote (d0 : List Byte) (n0 : Int) (l d : List Byte) (n : Int) : Prop := n = n0 + l.length ∧ n ≤ d.length ∧ d.take n.toNat = d0.take n0.toNat ++ l
/-- `d[:di]` is sequences up to `a` in `src`. -/
def Added (d dict src : List Byte) (di a : Int) : Prop :=
  0 ≤ di ∧ 0 ≤ a ∧ di ≤ d.length ∧ Seqs (dict ++ src) dict.length (d.take di.toNat) (dict.length + a.toNat)
/-- The `n` bytes of `src` at `si` are those `off` before them. -/
def Copies (dict src : List Byte) (si off n : Int) : Prop := 1 ≤ off ∧ off ≤ 65535 ∧ off ≤ dict.length + si ∧
  ∀ i, i < n.toNat → (dict ++ src).getD (dict.length + si.toNat + i) 0 = (dict ++ src).getD (dict.length + si.toNat + i - off.toNat) 0

variable {d d' d1 dict src l : List Byte} {di di' a si off n : Int}
theorem piece_src (a n : Nat) : piece (dict ++ src) (dict.length + a) n = piece src a n := by
  simp only [piece, List.drop_append, Nat.add_sub_cancel_left]; rw [List.drop_eq_nil_of_le (Nat.le_add_right ..), List.nil_append]
theorem drop_src (a : Nat) : (dict ++ src).drop (dict.length + a) = src.drop a := by
  rw [List.drop_append, Nat.add_sub_cancel_left, List.drop_eq_nil_of_le (Nat.le_add_right ..), List.nil_append]

theorem Added.zero : Added d dict src 0 0 := ⟨by omega, by omega, by omega, by simpa using Seqs.nil⟩
theorem Added.le (h : Added d dict src di a) : a ≤ src.length := by
  have := h.2.2.2.le (by simp); have := h.2.1; simp at *; omega
theorem Added.next' (h : Added d dict src di a) (c : Copies dict src si off n) (le : a ≤ si) (n4 : 4 ≤ n) (z : si + 14 ≤ src.length) (z' : si + n + 5 ≤ src.length) :
    Seqs (dict ++ src) dict.length (d.take di.toNat ++ encSeq (piece src a.toNat (si.toNat - a.toNat)) off.toNat n.toNat) (dict.length + (si + n).toNat) := by
  obtain ⟨_, a0, _, s⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := c
  have := s.snoc (s := dict.length + si.toNat) (m := n.toNat) (off := off.toNat) (by omega) (by omega) (by omega) (by omega) (by omega) c4
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  rw [show dict.length + si.toNat - (dict.length + a.toNat) = si.toNat - a.toNat by omega, piece_src] at this
  rwa [show dict.length + (si + n).toNat = dict.length + si.toNat + n.toNat by omega]
theorem Added.next (h : Added d dict src di a) (c : Copies dict src si off n) (le : a ≤ si) (n4 : 4 ≤ n) (z : si + 14 ≤ src.length) (z' : si + n + 5 ≤ src.length)
    (w : Wrote d di (encSeq (piece src a.toNat (si.toNat - a.toNat)) off.toNat n.toNat) d' di') : Added d' dict src di' (si + n) :=
  ⟨by have := h.1; have := w.1; omega, by have := h.2.1; omega, w.2.1, by rw [w.2.2]; exact h.next' c le n4 z z'⟩

/-! ### Where it gives up, `d` is too short -/
theorem short_of_core {enc : List Byte} {e : Nat} (s : Seqs (dict ++ src) dict.length enc e) (h : d.length ≤ enc.length) : d.length < bound src.length := by
  have := Bridge.short_core s (s.le (by simp)) h
  rwa [List.length_append, Nat.add_sub_cancel_left] at this
theorem Added.short (h : Added d dict src di a) (l : d.length ≤ di) : d.length < bound src.length :=
  short_of_core h.2.2.2 (by have := h.1; rw [List.length_take]; omega)
theorem Added.short_seq (h : Added d dict src di a) (c : Copies dict src si off n) (le : a ≤ si) (n4 : 4 ≤ n) (z : si + 14 ≤ src.length) (z' : si + n + 5 ≤ src.length)
    (s : d.length < di + (encSeq (piece src a.toNat (si.toNat - a.toNat)) off.toNat n.toNat).length) : d.length < bound src.length :=
  short_of_core (h.next' c le n4 z z') (by have := h.1; have := h.2.2.1; rw [List.length_append, List.length_take]; omega)
/-- There is no room for the last literals, or what precedes them. -/
theorem Added.short_last (h : Added d dict src di a) (s : d.length < di + 1 + (ext (src.length - a.toNat)).length + (src.length - a)) : d.length < bound src.length := by
  have hs := h.2.2.2.size; have := h.le; obtain ⟨h1, h2, h3, _⟩ := h
  rw [List.length_take] at hs
  rw [ext_length] at s; simp only [bound]; split at s <;> omega

/-! ### The last literals -/
theorem Added.headed (h : Added d dict src di a) (l : di < d.length) (w : Wrote (d.set di.toNat (b (nib (src.length - a.toNat) * 16))) (di + 1) (ext (src.length - a.toNat)) d' di') :
    Headed d' (dict ++ src) dict.length di'.toNat (dict.length + a.toNat) := by
  have le := h.le; obtain ⟨h1, h2, h3, s⟩ := h
  obtain ⟨w1, w2, w3⟩ := w
  refine ⟨by omega, by rw [List.length_append]; omega, _, s, ?_, ?_⟩
  · rw [List.length_append, List.length_take, show dict.length + src.length - (dict.length + a.toNat) = src.length - a.toNat by omega]; omega
  · rw [w3, show (di + 1).toNat = di.toNat + 1 by omega, take_set (by omega), drop_src]
    simp [encLast]
theorem Headed.valid {n a : Nat} (h : Headed d (dict ++ src) dict.length n (dict.length + a)) (c : d'.take (n + (src.length - a)) = d.take n ++ src.drop a) :
    Valid dict src (d'.take (n + (src.length - a))) := by
  have e : (dict ++ src).length - (dict.length + a) = src.length - a := by rw [List.length_append]; omega
  have := Bridge.headed_block (d' := d') h (by rw [e, drop_src]; exact c)
  rwa [e, List.take_left, List.drop_left] at this

/-! ### Writes -/
theorem Wrote.nil (h : n ≤ d.length) : Wrote d n [] d n := ⟨by simp, h, by simp⟩
theorem Wrote.put {n0 : Int} {d0 : List Byte} (w : Wrote d0 n0 l d n) (h0 : 0 ≤ n) (h : n < d.length) (x : Byte) : Wrote d0 n0 (l ++ [x]) (d.set n.toNat x) (n + 1) :=
  ⟨by have := w.1; simp; omega, by simp; omega, by rw [show (n + 1).toNat = n.toNat + 1 by omega, take_set (by omega), w.2.2, List.append_assoc]⟩
theorem Wrote.trans {n0 n1 n2 : Int} {d0 d1 d2 l1 l2 : List Byte} (w : Wrote d0 n0 l1 d1 n1) (w' : Wrote d1 n1 l2 d2 n2) : Wrote d0 n0 (l1 ++ l2) d2 n2 :=
  ⟨by have := w.1; have := w'.1; simp; omega, w'.2.1, by rw [w'.2.2, w.2.2, List.append_assoc]⟩

/-- What `writeSequence` writes, piece by piece. -/
theorem encSeq_pieces (l : List Byte) (o m : Nat) : encSeq l o (m + 4) = [b (nib l.length * 16 + nib m)] ++ ext l.length ++ l ++ [b (o % 256)] ++ [b (o / 256)] ++ ext m := by
  simp [encSeq]
theorem encSeq_len (l : List Byte) (o m : Nat) : (encSeq l o (m + 4)).length = 1 + (ext l.length).length + l.length + 2 + (ext m).length := by
  rw [encSeq_pieces]; simp; omega

/-! ### Matches -/
/-- One byte earlier. -/
theorem Copies.back (h : Copies dict src si off 4) (s0 : 0 < si) (r : off < dict.length + si)
    (e : (dict ++ src).getD (dict.length + si.toNat - 1) 0 = (dict ++ src).getD (dict.length + si.toNat - 1 - off.toNat) 0) : Copies dict src (si - 1) off 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, by omega, fun i hi => ?_⟩
  rw [show dict.length + (si - 1).toNat + i = dict.length + si.toNat - 1 + i by omega]
  cases i with
  | zero => exact e
  | succ i => have := h4 i (by omega); rwa [show dict.length + si.toNat - 1 + (i + 1) = dict.length + si.toNat + i by omega]
/-- More bytes. -/
theorem Copies.more {m : Int} (h : Copies dict src si off n) (n0 : 0 ≤ n) (m0 : 0 ≤ m)
    (e : ∀ i, i < m.toNat → (dict ++ src).getD (dict.length + si.toNat + (n.toNat + i)) 0 = (dict ++ src).getD (dict.length + si.toNat + (n.toNat + i) - off.toNat) 0) :
    Copies dict src si off (n + m) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_⟩
  by_cases c : i < n.toNat
  · exact h4 i c
  · have := e (i - n.toNat) (by omega)
    rwa [show n.toNat + (i - n.toNat) = i by omega] at this
end DictGo
