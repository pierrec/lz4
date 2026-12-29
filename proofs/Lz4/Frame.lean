import Lz4.TCB.Frame
import Lz4.Format
/-! # A file has one reading -/
namespace Fmt
open Lz4.Block (Byte)

theorem b_inj {m n : Nat} (h : b m = b n) : m % 256 = n % 256 := by simpa [b, BitVec.toNat_ofNat] using congrArg BitVec.toNat h
theorem le_length : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, _ => congrArg (· + 1) (le_length k _)
/-- What starts with a number of `k` bytes starts with no other one. -/
theorem le_inj {k m n : Nat} {r s : List Byte} (hm : m < 256 ^ k) (hn : n < 256 ^ k) (h : le k m ++ r = le k n ++ s) : m = n ∧ r = s := by
  induction k generalizing m n with
  | zero => simp only [Nat.pow_zero] at hm hn; exact ⟨by omega, h⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hm hn
    have h := List.cons.inj h
    have a := b_inj h.1
    have b := ih (by omega) (by omega) h.2
    exact ⟨by omega, b.2⟩
theorem le4 {m n : Nat} {r s : List Byte} (hm : m < 4294967296) (hn : n < 4294967296) (h : le 4 m ++ r = le 4 n ++ s) : m = n ∧ r = s := le_inj (k := 4) hm hn h
/-- Two lists that start with parts of the same length. -/
theorem parts {a c r s : List Byte} (l : a.length = c.length) (h : a ++ r = c ++ s) : a = c ∧ r = s := List.append_inj h l

namespace Desc
variable {d d1 d2 : Desc} {r s : List Byte}
theorem max_lt (o : d.Ok) : d.max < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) (by have := o.2.2.2; omega)
theorem fields_inj (o1 : d1.Ok) (o2 : d2.Ok) (h : d1.fields ++ r = d2.fields ++ s) : d1 = d2 ∧ r = s := by
  obtain ⟨l1, b1, c1, n1, i1, m1⟩ := d1
  obtain ⟨l2, b2, c2, n2, i2, m2⟩ := d2
  obtain ⟨a1, a2, a3, a4⟩ := o1
  obtain ⟨a1', a2', a3', a4'⟩ := o2
  dsimp only at *
  simp only [fields, List.cons_append, List.cons.injEq] at h
  obtain ⟨hf, hm, h⟩ := h
  have hf := b_inj hf; have hm := b_inj hm
  have u : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have t : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
  simp only [flg] at hf
  have := u (!l1); have := u (!l2); have := u b1; have := u b2; have := u c1; have := u c2
  have := u n1.isSome; have := u n2.isSome; have := u i1.isSome; have := u i2.isSome
  have hl : l1 = l2 := by simpa using t (!l1) (!l2) (by omega)
  have hb := t b1 b2 (by omega)
  have hc := t c1 c2 (by omega)
  have hn := t n1.isSome n2.isSome (by omega)
  have hi := t i1.isSome i2.isSome (by omega)
  have hm : m1 = m2 := by omega
  subst hl hb hc hm
  rw [List.append_assoc, List.append_assoc] at h
  have ⟨en, h⟩ : n1 = n2 ∧ i1.elim [] (le 4) ++ r = i2.elim [] (le 4) ++ s := by
    match n1, n2, hn with
    | none, none, _ => exact ⟨rfl, h⟩
    | some a, some c, _ => have := le_inj (k := 8) (a1 a rfl) (a1' c rfl) h; exact ⟨congrArg _ this.1, this.2⟩
  have ⟨ei, h⟩ : i1 = i2 ∧ r = s := by
    match i1, i2, hi with
    | none, none, _ => exact ⟨rfl, h⟩
    | some a, some c, _ => have := le_inj (k := 4) (a2 a rfl) (a2' c rfl) h; exact ⟨congrArg _ this.1, this.2⟩
  exact ⟨by rw [en, ei], h⟩
theorem header_inj (o1 : d1.Ok) (o2 : d2.Ok) (h : d1.header ++ r = d2.header ++ s) : d1 = d2 ∧ r = s := by
  simp only [header, List.append_assoc] at h
  have ⟨e, h⟩ := fields_inj o1 o2 (le4 (by decide) (by decide) h).2
  subst e; exact ⟨rfl, List.append_cancel_left h⟩
theorem blockSum_length (d : Desc) (x y : List Byte) : (d.blockSum x).length = (d.blockSum y).length := by
  unfold blockSum; split <;> simp [le_length]
end Desc

/-- The data of a compressed block is not empty, so its size is not the end mark. -/
theorem Block.pos {dict data out} (h : Block dict data out) : 0 < data.length := by
  cases data with
  | nil => exact absurd h (no_empty_block _ _)
  | cons => simp
/-- The data of a block, and what follows it, from what has its size, its data, its checksum and the rest. -/
theorem data_inj {d : Desc} {x y r s : List Byte} (l : x.length = y.length) (h : x ++ (d.blockSum x ++ r) = y ++ (d.blockSum y ++ s)) : x = y ∧ r = s := by
  have ⟨e, h⟩ := parts l h
  exact ⟨e, (parts (d.blockSum_length x y) h).2⟩
/-- Blocks up to an end mark have one reading. -/
theorem Blocks.unique {d : Desc} (o : d.Ok) {dict out e1 f1} (h1 : Blocks d dict out e1 f1) : ∀ {e2 f2 r s}, Blocks d dict out e2 f2 →
    e1 ++ (le 4 0 ++ r) = e2 ++ (le 4 0 ++ s) → e1 = e2 ∧ f1 = f2 ∧ r = s := by
  have M := d.max_lt o
  induction h1 with
  | nil out =>
    intro e2 f2 r s h2 h
    cases h2 with
    | nil => exact ⟨rfl, rfl, List.append_cancel_left h⟩
    | compressed b l =>
      have := b.pos; simp only [List.append_assoc, List.nil_append] at h
      have := (le4 (by decide) (by omega) h).1; omega
    | uncompressed l => simp only [List.append_assoc, List.nil_append] at h; have := (le4 (by decide) (by omega) h).1; omega
  | compressed b l l' _ ih =>
    intro e2 f2 r s h2 h
    have p := b.pos
    simp only [List.append_assoc] at h
    cases h2 with
    | nil => have := (le4 (by omega) (by decide) h).1; omega
    | compressed b2 l2 l2' h2 =>
      simp only [List.append_assoc] at h
      have ⟨e, h⟩ := le4 (by omega) (by omega) h
      have ⟨e, h'⟩ := data_inj e h
      subst e; have e := b.unique b2; subst e
      have ⟨e, h⟩ := ih h2 h'
      exact ⟨by rw [e], h⟩
    | uncompressed l2 => simp only [List.append_assoc] at h; have := (le4 (by omega) (by omega) h).1; omega
  | uncompressed l _ ih =>
    intro e2 f2 r s h2 h
    simp only [List.append_assoc] at h
    cases h2 with
    | nil => have := (le4 (by omega) (by decide) h).1; omega
    | compressed b2 l2 => simp only [List.append_assoc] at h; have := (le4 (by omega) (by omega) h).1; omega
    | uncompressed l2 h2 =>
      simp only [List.append_assoc] at h
      have ⟨e, h⟩ := le4 (by omega) (by omega) h
      have ⟨e, h'⟩ := data_inj (by omega) h
      subst e; have ⟨e, h⟩ := ih h2 h'
      exact ⟨by rw [e], h⟩
/-- What starts with a frame starts with no other one, and the frame has one reading. -/
theorem Frame.unique {dict f1 f2 o1 o2 r s} (h1 : Frame dict f1 o1) (h2 : Frame dict f2 o2) (h : f1 ++ r = f2 ++ s) : f1 = f2 ∧ o1 = o2 ∧ r = s := by
  obtain ⟨d1, e1, ok1, b1, _, rfl⟩ := h1
  obtain ⟨d2, e2, ok2, b2, _, rfl⟩ := h2
  simp only [List.append_assoc] at h
  have ⟨e, h'⟩ := Desc.header_inj ok1 ok2 h
  subst e
  have ⟨e, e', h⟩ := b1.unique ok1 b2 h'
  subst e e'; exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h)))⟩

theorem legacy_bound : Lz4.Enc.bound legacyMax < 0x184C2102 := by decide
theorem legacy_max : legacyMax = 8388608 := rfl
/-- What can follow the blocks of a legacy frame: nothing that starts with another block. -/
def Ends (r : List Byte) : Prop := ∀ n rest, n ≤ Lz4.Enc.bound legacyMax ∨ 2 ^ 31 ≤ n ∧ n ≤ 2 ^ 31 + legacyMax → rest ≠ [] → r ≠ le 4 n ++ rest
/-- Frames that are not empty start with a magic number. -/
theorem Frames.magic {dict file out} (h : Frames dict file out) : file = [] ∨ ∃ m rest, 0x184C2102 ≤ m ∧ m < 2 ^ 31 ∧ file = le 4 m ++ rest := by
  cases h with
  | nil => exact .inl rfl
  | frame h _ => obtain ⟨d, e, _, _, _, rfl⟩ := h; exact .inr ⟨0x184D2204, _, by decide, by decide, by simp only [Desc.header, List.append_assoc]; rfl⟩
  | legacy _ _ => exact .inr ⟨0x184C2102, _, by decide, by decide, rfl⟩
  | skippable k _ _ => exact .inr ⟨_, _, by omega, by omega, rfl⟩
theorem Frames.ends {dict file out} (h : Frames dict file out) : Ends file := by
  intro n rest l _ e
  have B := legacy_bound; have M := legacy_max
  rcases h.magic with rfl | ⟨m, r, h1, h2, rfl⟩
  · have := congrArg List.length e; simp [le_length] at this; omega
  · have := (le4 (by omega) (by omega) e).1; omega
/-- Four bytes are too few for a block, whose data is not empty. -/
theorem ends_le (n : Nat) : Ends (le 4 n) := by
  intro m rest _ ne e
  have := congrArg List.length e; simp only [List.length_append, le_length] at this
  exact ne (List.length_eq_zero_iff.1 (by omega))
theorem ne_nil {a b : List Byte} (h : 0 < a.length) : a ++ b ≠ [] := by intro e; have := congrArg List.length e; simp at this; simp [this.1] at h
/-- The blocks of a legacy frame, up to what ends it, have one reading. -/
theorem LegacyBlocks.unique {e1 o1} (h1 : LegacyBlocks e1 o1) : ∀ {e2 o2 r s}, LegacyBlocks e2 o2 → Ends r → Ends s →
    e1 ++ r = e2 ++ s → e1 = e2 ∧ o1 = o2 ∧ r = s := by
  have B := legacy_bound; have M := legacy_max
  induction h1 with
  | nil =>
    intro e2 o2 r s h2 hr hs h
    cases h2 with
    | nil => exact ⟨rfl, rfl, h⟩
    | compressed b l => simp only [List.append_assoc, List.nil_append] at h; exact absurd h (hr _ _ (.inl l) (ne_nil b.pos))
    | uncompressed p l => simp only [List.append_assoc, List.nil_append] at h; exact absurd h (hr _ _ (.inr ⟨by omega, by omega⟩) (ne_nil p))
  | compressed b l l' _ ih =>
    intro e2 o2 r s h2 hr hs h
    simp only [List.append_assoc] at h
    cases h2 with
    | nil => exact absurd h.symm (hs _ _ (.inl l) (ne_nil b.pos))
    | compressed b2 l2 l2' h2 =>
      simp only [List.append_assoc] at h
      have ⟨e, h⟩ := le4 (by omega) (by omega) h
      have ⟨e, h'⟩ := parts e h
      subst e; have e := b.unique b2; subst e
      have ⟨e, e', h⟩ := ih h2 hr hs h'
      exact ⟨by rw [e], by rw [e'], h⟩
    | uncompressed _ l2 => simp only [List.append_assoc] at h; have := (le4 (by omega) (by omega) h).1; omega
  | uncompressed p l _ ih =>
    intro e2 o2 r s h2 hr hs h
    simp only [List.append_assoc] at h
    cases h2 with
    | nil => exact absurd h.symm (hs _ _ (.inr ⟨by omega, by omega⟩) (ne_nil p))
    | compressed _ l2 => simp only [List.append_assoc] at h; have := (le4 (by omega) (by omega) h).1; omega
    | uncompressed _ l2 h2 =>
      simp only [List.append_assoc] at h
      have ⟨e, h⟩ := le4 (by omega) (by omega) h
      have ⟨e, h'⟩ := parts (by omega) h
      subst e; have ⟨e, e', h⟩ := ih h2 hr hs h'
      exact ⟨by rw [e], by rw [e'], h⟩

theorem Frames.unique {dict file o1 o2} (h1 : Frames dict file o1) (h2 : Frames dict file o2) : o1 = o2 := by
  suffices ∀ {f1 o1}, Frames dict f1 o1 → ∀ {f2 o2}, Frames dict f2 o2 → f1 = f2 → o1 = o2 from this h1 h2 rfl
  clear h1 h2
  have H (d : Desc) (r : List Byte) : d.header ++ r = le 4 0x184D2204 ++ (d.fields ++ [b (xxh32 d.fields / 256)] ++ r) := by simp only [Desc.header, List.append_assoc]
  intro f1 o1 h1
  induction h1 with
  | nil =>
    intro f2 o2 h2 h
    cases h2 with
    | nil => rfl
    | frame f _ => obtain ⟨d, _, _, _, _, rfl⟩ := f; have := congrArg List.length h; simp [Desc.header, le_length] at this
    | legacy _ _ => have := congrArg List.length h; simp [le_length] at this; omega
    | skippable _ _ _ => have := congrArg List.length h; simp [le_length] at this; omega
  | frame f1 _ ih =>
    intro f2 o2 h2 h
    cases h2 with
    | nil => obtain ⟨d, _, _, _, _, rfl⟩ := f1; have := congrArg List.length h; simp [Desc.header, le_length] at this
    | frame f2 h2 => have ⟨_, e, h⟩ := f1.unique f2 h; rw [e, ih h2 h]
    | legacy _ _ => obtain ⟨d, _, _, _, _, rfl⟩ := f1; rw [List.append_assoc, H] at h; have := (le4 (by decide) (by decide) h).1; omega
    | skippable _ _ _ => obtain ⟨d, _, _, _, _, rfl⟩ := f1; rw [List.append_assoc, H] at h; have := (le4 (by decide) (by omega) h).1; omega
  | legacy b1 f1 ih =>
    intro f2 o2 h2 h
    cases h2 with
    | nil => have := congrArg List.length h; simp [le_length] at this
    | frame f _ => obtain ⟨d, _, _, _, _, rfl⟩ := f; rw [List.append_assoc, H] at h; have := (le4 (by decide) (by decide) h).1; omega
    | legacy b2 f2 => have ⟨_, e, h⟩ := b1.unique b2 f1.ends f2.ends (le4 (by decide) (by decide) h).2; rw [e, ih f2 h]
    | skippable _ _ _ => have := (le4 (by decide) (by omega) h).1; omega
  | skippable k1 l1 _ ih =>
    intro f2 o2 h2 h
    cases h2 with
    | nil => have := congrArg List.length h; simp [le_length] at this
    | frame f _ => obtain ⟨d, _, _, _, _, rfl⟩ := f; rw [List.append_assoc, H] at h; have := (le4 (by omega) (by decide) h).1; omega
    | legacy _ _ => have := (le4 (by omega) (by decide) h).1; omega
    | skippable k2 l2 h2 =>
      have ⟨_, h⟩ := le4 (by omega) (by omega) h
      have ⟨e, h⟩ := le4 (by omega) (by omega) h
      exact ih h2 (parts e h).2

/-- Four bytes are too few for frames that have data. -/
theorem Frames.short {dict n x} (h : Frames dict (le 4 n) x) : x = [] := by
  generalize e : le 4 n = f at h
  have e := congrArg List.length e; rw [le_length] at e
  cases h with
  | nil => rfl
  | frame h _ => obtain ⟨d, _, _, _, _, rfl⟩ := h; simp [Desc.header, le_length] at e
  | legacy b h =>
    simp only [List.length_append, le_length] at e
    cases b with
    | nil => cases h with
      | nil => rfl
      | frame h _ => obtain ⟨d, _, _, _, _, rfl⟩ := h; simp [Desc.header, le_length] at e
      | legacy _ _ => simp [le_length] at e
      | skippable _ _ _ => simp [le_length] at e
    | compressed _ _ _ _ => simp [le_length] at e
    | uncompressed _ _ _ => simp [le_length] at e
  | skippable _ _ _ => simp [le_length] at e

/-- A kernel image that is also frames has the same reading as those. -/
theorem KernelImage.frames {dict file o1 o2} (h1 : KernelImage file o1) (h2 : Frames dict file o2) : o1 = o2 := by
  obtain ⟨enc, b1, rfl⟩ := h1
  generalize e : le 4 0x184C2102 ++ (enc ++ le 4 o1.length) = f at h2
  cases h2 with
  | nil => have := congrArg List.length e; simp [le_length] at this
  | frame f _ => obtain ⟨d, _, _, _, _, rfl⟩ := f; simp only [Desc.header, List.append_assoc] at e; have := (le4 (by decide) (by decide) e).1; omega
  | legacy b2 h2 =>
    have ⟨_, e, h⟩ := b1.unique b2 (ends_le _) h2.ends (le4 (by decide) (by decide) e).2
    rw [← h] at h2; rw [h2.short, List.append_nil]; exact e
  | skippable _ _ _ => have := (le4 (by decide) (by omega) e).1; omega

/-- A file has at most one reading, given the dictionary. -/
theorem File.unique {dict file o1 o2} (h1 : File dict file o1) (h2 : File dict file o2) : o1 = o2 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h1.unique h2
  · exact (h2.frames h1).symm
  · exact h1.frames h2
  · obtain ⟨_, b1, rfl⟩ := h1; obtain ⟨_, b2, e⟩ := h2
    exact (b1.unique b2 (ends_le _) (ends_le _) (le4 (by decide) (by decide) e).2).2.1

/-- A file that can be read. Its first frame has linked blocks, one of them uncompressed, and all that is optional but a dictionary ID. The match
in the second refers to the first, and not to the dictionary. After it come a skippable frame and a legacy one. -/
theorem File.example : File [9] [
    0x04, 0x22, 0x4D, 0x18, 0x5C, 0x40, 15, 0, 0, 0, 0, 0, 0, 0, 0x7B,
    3, 0, 0, 0x80, 97, 98, 99, 0xFF, 0x53, 0xD1, 0x32,
    9, 0, 0, 0, 0x03, 3, 0, 0x50, 100, 101, 102, 103, 104, 0x1F, 0x7F, 0x71, 0x52,
    0, 0, 0, 0, 0x47, 0xC0, 0xBD, 0x2E,
    0x53, 0x2A, 0x4D, 0x18, 2, 0, 0, 0, 1, 2,
    0x02, 0x21, 0x4C, 0x18, 4, 0, 0, 0, 0x30, 97, 98, 99]
    [97, 98, 99, 97, 98, 99, 97, 98, 99, 97, 100, 101, 102, 103, 104, 97, 98, 99] := by
  let d : Desc := { linked := true, blockSums := true, contentSum := true, size := some 15, dictID := none, maxCode := 4 }
  have b2 : Block [9, 97, 98, 99] [0x03, 3, 0, 0x50, 100, 101, 102, 103, 104] [97, 98, 99, 97, 98, 99, 97, 100, 101, 102, 103, 104] :=
    ⟨encSeq [] 3 7, [97, 98, 99, 97, 98, 99, 97], [100, 101, 102, 103, 104], 0, by decide,
      .cons (lits := []) (m := [97, 98, 99, 97, 98, 99, 97]) (rest := []) (by decide) (by decide) (by decide) (by decide) (by unfold IsMatch; decide) (.nil _), by decide, rfl⟩
  have b3 : Block [] [0x30, 97, 98, 99] [97, 98, 99] := ⟨[], [], [97, 98, 99], 0, by decide, .nil _, by decide, rfl⟩
  have f : Frame [9] _ _ := ⟨d, _, ⟨by simp [d], by simp [d], by decide, by decide⟩,
    .uncompressed (data := [97, 98, 99]) (by decide) (.compressed b2 (by decide) (by decide) (.nil _)), by simp [d], rfl⟩
  have F := Frames.frame f (.skippable (k := 3) (data := [1, 2]) (by decide) (by decide) (.legacy (.compressed b3 (by decide) (by decide) .nil) .nil))
  have e : ∀ {f g o : List Byte}, Frames [9] f o → f = g → File [9] g o := fun h e => .inl (e ▸ h)
  exact e F (by decide +kernel)

/-- One with what the format does not have and is allowed: a legacy frame with an uncompressed block, and then its size, as in a kernel image. -/
theorem File.legacy_example : File [] [0x02, 0x21, 0x4C, 0x18, 4, 0, 0, 0, 0x30, 97, 98, 99, 2, 0, 0, 0x80, 100, 101, 5, 0, 0, 0] [97, 98, 99, 100, 101] := by
  have b : Block [] [0x30, 97, 98, 99] [97, 98, 99] := ⟨[], [], [97, 98, 99], 0, by decide, .nil _, by decide, rfl⟩
  exact .inr ⟨_, .compressed b (by decide) (by decide) (.uncompressed (data := [100, 101]) (by decide) (by decide) .nil), rfl⟩
end Fmt
