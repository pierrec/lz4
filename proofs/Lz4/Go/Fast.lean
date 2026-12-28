import Lz4.Contract.Fast
/-! Facts about sequences and blocks: how long they are, and that a block decodes to its input. -/
namespace Lz4.Enc
open Lz4.Block (Byte)
open Fmt (b nib ext encSeq encLast)

theorem ext_length (n : Nat) : (ext n).length = if n < 15 then 0 else (n - 15) / 255 + 1 := by
  unfold ext; split <;> simp
theorem encSeq_length (l : List Byte) (off m : Nat) :
    (encSeq l off m).length = 3 + l.length + (ext l.length).length + (ext (m - 4)).length := by
  simp only [encSeq, List.length_cons, List.length_append]; omega
theorem piece_length {src : List Byte} {a n : Nat} (h : a + n ≤ src.length) : (piece src a n).length = n := by
  simp only [piece, List.length_take, List.length_drop]; omega

theorem Seqs.ge {src k enc a} (h : Seqs src k enc a) : k ≤ a := by
  induction h <;> omega
theorem Seqs.le {src k enc a} (h : Seqs src k enc a) (hk : k ≤ src.length) : a ≤ src.length := by
  cases h <;> omega

/-- Sequences take little more room than what they stand for. -/
theorem Seqs.size {src k enc a} (h : Seqs src k enc a) : 255 * enc.length ≤ 256 * (a - k) := by
  induction h with
  | nil => simp
  | @snoc enc a s m off h0 h1 h2 _ _ _ _ h3 h4 ih =>
    have := h0.ge
    rw [List.length_append, encSeq_length, piece_length (by omega), ext_length, ext_length]
    split <;> split <;> omega

/-- More sequences after these. -/
theorem Seqs.append {src k e1 a} (h : Seqs src k e1 a) {e2 a'} (h' : Seqs src a e2 a') : Seqs src k (e1 ++ e2) a' := by
  induction h' with
  | nil => simpa using h
  | snoc _ h1 h2 h3 h4 h5 h6 h7 h8 ih => rw [← List.append_assoc]; exact .snoc ih h1 h2 h3 h4 h5 h6 h7 h8

/-! ## Decoding gives back the input -/
theorem piece_all {src : List Byte} {a n : Nat} : src.take a ++ piece src a n = src.take (a + n) := by
  simp only [piece]; rw [List.take_add]

theorem Fmt_snoc {dict out enc mid : List Byte} (h : Fmt.Seqs dict out enc mid) {lits m : List Byte} {off : Nat} (h4 : 4 ≤ m.length)
    (h1 : 1 ≤ off) (h2 : off ≤ 65535) (h3 : off ≤ dict.length + (mid ++ lits).length) (hm : Fmt.IsMatch dict (mid ++ lits) m off) :
    Fmt.Seqs dict out (enc ++ encSeq lits off m.length) (mid ++ lits ++ m) := by
  induction h with
  | nil => have := Fmt.Seqs.cons (dict := dict) h4 h1 h2 h3 hm (.nil _); simpa using this
  | cons a b c d e _ ih => rw [List.append_assoc]; exact .cons a b c d e (ih h3 hm)

theorem Seqs.fmt {src k enc a} (h : Seqs src k enc a) (hk : k ≤ src.length) : Fmt.Seqs (src.take k) [] enc ((src.take a).drop k) := by
  induction h with
  | nil => simpa using Fmt.Seqs.nil _
  | @snoc enc a s m off h0 h1 h2 h3 h4 h5 h6 h7 h8 ih =>
    have g := h0.ge
    have l0 : (src.take k).length = k := by rw [List.length_take]; omega
    have grow {x n : Nat} (hx : k ≤ x) (hn : x + n ≤ src.length) : (src.take x).drop k ++ piece src x n = (src.take (x + n)).drop k := by
      rw [← piece_all, List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    have l1 : (src.take a).drop k ++ piece src a (s - a) = (src.take s).drop k := by rw [grow g (by omega)]; congr 2; omega
    have l2 : (piece src s m).length = m := piece_length (by omega)
    have l3 : ((src.take s).drop k).length = s - k := by rw [List.length_drop, List.length_take]; omega
    have all {x : Nat} (hx : k ≤ x) : src.take k ++ (src.take x).drop k = src.take x := by
      rw [show src.take k = (src.take x).take k by rw [List.take_take, Nat.min_eq_left hx], List.take_append_drop]
    have := Fmt_snoc ih (lits := piece src a (s - a)) (m := piece src s m) (off := off) (by omega) h3 h4
      (by rw [l1, l0, l3]; omega) (by
        intro i hi
        rw [l2] at hi
        rw [l1, List.append_assoc, grow (by omega) (by omega), all (by omega), l0, l3, show k + (s - k) + i = s + i by omega]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
        have := h6 i hi
        simp only [List.getD_eq_getElem?_getD] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this ⊢
        simpa using this)
    rw [l2, l1, grow (by omega) (by omega)] at this; exact this

/-- **A valid block decodes to `src`**, and to nothing else, by the decoder's spec. -/
theorem Valid.decode {dict src block} (h : Valid dict src block) {cap} (hc : src.length ≤ cap) : Lz4.Block.decode dict cap block = some src := by
  obtain ⟨enc, a, h, rfl⟩ := h
  have g := h.ge
  have f := h.fmt (by simp)
  rw [List.take_left] at f
  refine Fmt.valid_accepted ⟨enc, _, (dict ++ src).drop a, 0, by omega, f, rfl, ?_⟩ hc
  have := congrArg (List.drop dict.length) (List.take_append_drop a (dict ++ src))
  rw [List.drop_left] at this
  by_cases l : a ≤ (dict ++ src).length
  · rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)] at this; exact this.symm
  · exact absurd (h.le (by simp)) l

/-- A compressor may use only the end of a dictionary: its block also decodes with all of it. -/
theorem Valid.longer {dict src block} (h : Valid dict src block) (p : List Byte) : Valid (p ++ dict) src block := by
  obtain ⟨enc, a, h, rfl⟩ := h
  rw [Valid, List.append_assoc]
  generalize dict ++ src = w at h ⊢
  have cut (x : Nat) : (p ++ w).drop (p.length + x) = w.drop x := by rw [← List.drop_drop, List.drop_left]
  refine ⟨enc, p.length + a, ?_, by rw [cut]⟩
  rw [List.length_append]
  induction h with
  | nil => exact .nil
  | @snoc enc a s m off _ h1 h2 h3 h4 h5 h6 h7 h8 ih =>
    have at_ (x : Nat) : (p ++ w).getD (p.length + x) 0 = w.getD x 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]; congr 2; omega
    have := Seqs.snoc (s := p.length + s) (m := m) (off := off) ih (by omega) h2 h3 h4 (by omega)
      (fun i hi => by rw [Nat.add_assoc, at_, show p.length + (s + i) - off = p.length + (s + i - off) by omega, at_]; exact h6 i hi)
      (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    rw [piece, cut, show p.length + s - (p.length + a) = s - a by omega, Nat.add_assoc] at this
    exact this

end Lz4.Enc
