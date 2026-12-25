import Lz4.Spec.Encode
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

theorem Seqs.le {src enc a} (h : Seqs src enc a) : a ≤ src.length := by
  cases h <;> omega

/-- Sequences take little more room than what they stand for. -/
theorem Seqs.size {src enc a} (h : Seqs src enc a) : 255 * enc.length ≤ 256 * a := by
  induction h with
  | nil => simp
  | @snoc enc a s m off _ h1 h2 _ _ _ _ h3 h4 ih =>
    rw [List.length_append, encSeq_length, piece_length (by omega), ext_length, ext_length]
    split <;> split <;> omega

/-! ## Decoding gives back the input -/
theorem piece_all {src : List Byte} {a n : Nat} : src.take a ++ piece src a n = src.take (a + n) := by
  simp only [piece]; rw [List.take_add]

theorem Fmt_snoc {out enc mid : List Byte} (h : Fmt.Seqs [] out enc mid) {lits m : List Byte} {off : Nat} (h4 : 4 ≤ m.length)
    (h1 : 1 ≤ off) (h2 : off ≤ 65535) (h3 : off ≤ (mid ++ lits).length) (hm : Fmt.IsMatch [] (mid ++ lits) m off) :
    Fmt.Seqs [] out (enc ++ encSeq lits off m.length) (mid ++ lits ++ m) := by
  induction h with
  | nil => have := Fmt.Seqs.cons (dict := []) h4 h1 h2 (by simpa using h3) hm (.nil _); simpa using this
  | cons a b c d e _ ih => rw [List.append_assoc]; exact .cons a b c d e (ih h3 hm)

theorem Seqs.fmt {src enc a} (h : Seqs src enc a) : Fmt.Seqs [] [] enc (src.take a) := by
  induction h with
  | nil => simpa using Fmt.Seqs.nil _
  | @snoc enc a s m off _ h1 h2 h3 h4 h5 h6 h7 h8 ih =>
    have l1 : (src.take a ++ piece src a (s - a)) = src.take s := by rw [piece_all]; congr 1; omega
    have l2 : (piece src s m).length = m := piece_length (by omega)
    have := Fmt_snoc ih (lits := piece src a (s - a)) (m := piece src s m) (off := off) (by omega) h3 h4
      (by rw [l1, List.length_take]; omega) (by
        intro i hi
        rw [l2] at hi
        rw [l1, List.nil_append, piece_all, List.length_nil, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
        have := h6 i hi
        simp only [List.getD_eq_getElem?_getD] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this ⊢
        simpa using this)
    rw [l2, l1, piece_all] at this; exact this

/-- **A valid block decodes to `src`**, and to nothing else, by the decoder's spec. -/
theorem Valid.decode {src block} (h : Valid src block) {cap} (hc : src.length ≤ cap) : Lz4.Block.decode [] cap block = some src := by
  obtain ⟨enc, a, h, rfl⟩ := h
  exact Fmt.valid_accepted ⟨enc, src.take a, src.drop a, 0, by omega, h.fmt, rfl, by simp⟩ hc

#print axioms Valid.decode
end Lz4.Enc
