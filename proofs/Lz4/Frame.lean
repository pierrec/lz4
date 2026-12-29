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
theorem Reading.pos {dict data out} (h : Reading dict data out) : 0 < data.length := Or.elim h Block.pos fun h => List.length_pos_iff.2 h.1
theorem Reading.unique {dict data o1 o2} (h1 : Reading dict data o1) (h2 : Reading dict data o2) : o1 = o2 := by
  have a := (decode_iff dict (max o1.length o2.length) data o1).2 ⟨by omega, h1⟩
  rw [(decode_iff ..).2 ⟨by omega, h2⟩] at a; exact (Option.some.inj a).symm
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
/-- A size in 4 bytes is that size modulo 2^32. -/
theorem le_mod (k n : Nat) : le k (n % 256 ^ k) = le k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : n % 256 ^ (k + 1) / 256 = n / 256 % 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have e' : b (n % 256 ^ (k + 1)) = b n := by
      apply BitVec.eq_of_toNat_eq; simp only [b, BitVec.toNat_ofNat]; exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
    simp only [le]; rw [e', e, ih]
theorem Frame.magic {dict f out} (h : Frame dict f out) : ∃ t, 0 < t.length ∧ f = le 4 0x184D2204 ++ t := by
  obtain ⟨d, e, _, _, _, rfl⟩ := h; exact ⟨d.fields ++ [b (xxh32 d.fields / 256)] ++ (e ++ (le 4 0 ++ d.outSum out)), by simp only [List.length_append, List.length_singleton]; omega, by simp only [Desc.header, List.append_assoc]⟩
/-- What can start `file`, by its first four bytes. All of these differ, but for a size. -/
inductive Starts (dict : List Byte) (s : Option Nat) : Nat → List Byte → List Byte → Prop
  | frame {f new t file out} : Frame dict f new → 0 < t.length → f = le 4 0x184D2204 ++ t → File dict file out → Starts dict s 0x184D2204 (t ++ file) (new ++ out)
  | skippable {k data file out} : k < 16 → data.length < 2 ^ 32 → File dict file out → Starts dict s (0x184D2A50 + k) (le 4 data.length ++ (data ++ file)) out
  | legacy {file out} : Frames False dict (some (s.getD 0)) file out → Starts dict s 0x184C2102 file out
  | compressed {n data new file out} : s = some n → Reading [] data new → data.length ≤ Lz4.Enc.bound legacyMax →
      Frames False dict (some (n + new.length)) file out → Starts dict s data.length (data ++ file) (new ++ out)
  | uncompressed {n data file out} : s = some n → 0 < data.length → data.length ≤ legacyMax →
      Frames False dict (some (n + data.length)) file out → Starts dict s (2 ^ 31 + data.length) (data ++ file) (data ++ out)
  | empty {n m file out} : s = some n → m = 0 ∨ m = 2 ^ 31 → Frames False dict (some n) file out → Starts dict s m file out
  | size {n} : s = some n → Starts dict s (n % 2 ^ 32) [] []
theorem Frames.starts {dict s file out} (h : Frames False dict s file out) : file = [] ∧ out = [] ∨ ∃ m rest, m < 2 ^ 32 ∧ file = le 4 m ++ rest ∧ Starts dict s m rest out := by
  have B := legacy_bound; have M := legacy_max
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | frame f _ h => obtain ⟨t, l, e⟩ := f.magic; exact .inr ⟨_, _, by decide, by rw [e, List.append_assoc], .frame f l e h⟩
  | skippable k l _ h => exact .inr ⟨_, _, by omega, rfl, .skippable k l h⟩
  | legacy h => exact .inr ⟨_, _, by decide, rfl, .legacy h⟩
  | compressed b l _ h => exact .inr ⟨_, _, by omega, rfl, .compressed rfl b l h⟩
  | uncompressed p l h => exact .inr ⟨_, _, by omega, rfl, .uncompressed rfl p l h⟩
  | empty m _ h => exact .inr ⟨_, _, by omega, rfl, .empty rfl m h⟩
  | size => exact .inr ⟨_, [], Nat.mod_lt _ (by decide), by rw [List.append_nil]; exact (le_mod 4 _).symm, .size rfl⟩
theorem Frames.none_left {dict s out} (h : Frames False dict s [] out) : out = [] := by
  rcases h.starts with h | ⟨m, r, _, e, _⟩
  · exact h.2
  · have := congrArg List.length e; simp [le_length] at this; omega
/-- With nothing after its first four bytes, a file has no output. -/
theorem Starts.none_left {dict s m out} (h : Starts dict s m [] out) : out = [] := by
  generalize e : ([] : List Byte) = r at h
  have e := congrArg List.length e; rw [List.length_nil] at e
  cases h with
  | frame _ l _ _ => rw [List.length_append] at e; omega
  | skippable _ _ _ => simp [le_length] at e; omega
  | legacy h => have z := List.length_eq_zero_iff.1 e.symm; subst z; exact h.none_left
  | compressed _ b _ _ => have := b.pos; rw [List.length_append] at e; omega
  | uncompressed _ p _ _ => rw [List.length_append] at e; omega
  | empty _ _ h => have z := List.length_eq_zero_iff.1 e.symm; subst z; exact h.none_left
  | size _ => rfl
theorem Frames.unique {dict s file o1 o2} (h1 : Frames False dict s file o1) (h2 : Frames False dict s file o2) : o1 = o2 := by
  have B := legacy_bound; have M := legacy_max
  induction hn : file.length using Nat.strongRecOn generalizing s file o1 o2 with
  | ind n ih =>
  have ih {s r o1 o2} (l : r.length < file.length) (h1 : Frames False dict s r o1) (h2 : Frames False dict s r o2) : o1 = o2 := ih _ (hn ▸ l) h1 h2 rfl
  rcases h1.starts with ⟨rfl, rfl⟩ | ⟨m, r, lm, rfl, s1⟩
  · exact h2.none_left.symm
  rcases h2.starts with ⟨e, _⟩ | ⟨m', r', lm', e, s2⟩
  · have := congrArg List.length e; simp [le_length] at this
  obtain ⟨rfl, rfl⟩ := le4 lm lm' e
  clear e
  simp only [List.length_append, le_length] at ih
  by_cases z : r = []
  · subst z; rw [s1.none_left, s2.none_left]
  generalize em : m = m' at s2
  generalize er : r = r' at s2
  cases s1 with
  | frame f l e h =>
    cases s2 with
    | frame f' l' e' h' =>
      subst e e'; have er := congrArg (le 4 0x184D2204 ++ ·) er; simp only [← List.append_assoc] at er
      obtain ⟨_, rfl, rfl⟩ := f.unique f' er; rw [ih (by simp only [List.length_append]; omega) h h']
    | size _ => exact absurd er z
    | _ => omega
  | skippable k l h =>
    cases s2 with
    | skippable k' l' h' =>
      have ⟨e, h2⟩ := le4 (by omega) (by omega) er
      have ⟨_, e⟩ := parts e h2
      subst e; exact ih (by simp only [List.length_append]; omega) h h'
    | size _ => exact absurd er z
    | _ => omega
  | legacy h =>
    cases s2 with
    | legacy h' => subst er; exact ih (by omega) h h'
    | size _ => exact absurd er z
    | _ => omega
  | compressed e b l h =>
    have := b.pos; subst e
    cases s2 with
    | compressed e' b' l' h' =>
      cases e'; obtain ⟨rfl, rfl⟩ := parts em er
      have e := b.unique b'; subst e; rw [ih (by simp only [List.length_append]; omega) h h']
    | size _ => exact absurd er z
    | _ => omega
  | uncompressed e p l h =>
    subst e
    cases s2 with
    | uncompressed e' p' l' h' =>
      cases e'; obtain ⟨rfl, rfl⟩ := parts (by omega) er
      rw [ih (by simp only [List.length_append]; omega) h h']
    | compressed _ b' _ _ => have := b'.pos; omega
    | size _ => exact absurd er z
    | _ => omega
  | empty e m1 h =>
    subst e
    cases s2 with
    | empty e' m2 h' => cases e'; subst er; exact ih (by omega) h h'
    | compressed _ b' _ _ => have := b'.pos; omega
    | size _ => exact absurd er z
    | _ => omega
  | size => exact absurd rfl z
/-- A file has at most one reading, given the dictionary. -/
theorem File.unique {dict file o1 o2} (h1 : File dict file o1) (h2 : File dict file o2) : o1 = o2 := Frames.unique h1 h2
theorem Frames.mono {S T : Prop} {dict s file out} (i : T → S) (h : Frames S dict s file out) : Frames T dict s file out := by
  induction h with
  | nil => exact .nil
  | frame f a _ ih => exact .frame f (a ∘ i) ih
  | skippable k l a _ ih => exact .skippable k l (a ∘ i) ih
  | legacy _ ih => exact .legacy ih
  | compressed b l l' _ ih => exact .compressed b l l' ih
  | uncompressed p l _ ih => exact .uncompressed p l ih
  | empty m a _ ih => exact .empty m a ih
  | size => exact .size
theorem Clear.file {dict file out} (h : Clear dict file out) : File dict file out := h.mono False.elim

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
    .uncompressed (data := [97, 98, 99]) (by decide) (.compressed (.inl b2) (by decide) (by decide) (.nil _)), by simp [d], rfl⟩
  have F := Frames.frame (strict := False) (s := none) f (fun h => h.elim) (.skippable (k := 3) (data := [1, 2]) (by decide) (by decide) (fun h => h.elim) (.legacy (.compressed (.inl b3) (by decide) (by decide) .nil)))
  have e : ∀ {f g o : List Byte}, File [9] f o → f = g → File [9] g o := fun h e => e ▸ h
  exact e F (by decide +kernel)

/-- One with what the format does not have and is allowed: a block that stops after a match, an uncompressed one in a legacy frame, one with no
data, and then the size of the output, as in a kernel image. A skippable frame comes first, and the output is that of two legacy frames. -/
theorem File.legacy_example : File [] [0x50, 0x2A, 0x4D, 0x18, 1, 0, 0, 0, 9, 0x02, 0x21, 0x4C, 0x18, 6, 0, 0, 0, 0x31, 97, 98, 99, 2, 0,
    0x02, 0x21, 0x4C, 0x18, 2, 0, 0, 0x80, 100, 101, 0, 0, 0, 0x80, 10, 0, 0, 0] [97, 98, 99, 98, 99, 98, 99, 98, 100, 101] := by
  have b : StopsAfterMatch [] [0x31, 97, 98, 99, 2, 0] [97, 98, 99, 98, 99, 98, 99, 98] :=
    ⟨by decide, .cons (lits := [97, 98, 99]) (m := [98, 99, 98, 99, 98]) (rest := []) (off := 2) (by decide) (by decide) (by decide) (by decide) (by unfold IsMatch; decide) (.nil _)⟩
  exact .skippable (k := 0) (data := [9]) (by decide) (by decide) (fun h => h.elim) (.legacy (.compressed (.inr b) (by decide) (by decide) (.legacy
    (.uncompressed (data := [100, 101]) (by decide) (by decide) (.empty (m := 2 ^ 31) (.inr rfl) (by decide) .size)))))
end Fmt
