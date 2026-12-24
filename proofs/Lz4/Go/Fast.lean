import Lz4.Spec.Encode
/-! The Go around the assembly: `CompressBlock` in `block.go`, `compressBlockCore` and `compressChunk` in `encode_asm.go`,
copied by hand, so a reviewer has to compare them. `dst[:di]` is a list, and a store past `len(dst)` is a failure. -/
namespace Lz4.Enc
open Lz4.Block (Byte)
open Fmt (b nib ext encSeq encLast)

/-! ## The Go code -/
/-- `load64`. -/
def load64 (src : List Byte) (i : Nat) : Nat := (List.range 8).foldr (fun j n => (src.getD (i + j) 0).toNat + 256 * n) 0
/-- `blockHash(x) & (htSize - 1)`. -/
def blockHash (x : Nat) : Nat := x * 2 ^ 16 % 2 ^ 64 * 227718039650203 % 2 ^ 64 / 2 ^ 48 % 65536
def Table.put (t : Table) (h p : Nat) : Table :=
  ⟨fun i => if i = h then p % 65536 else t.pos i, fun i => if i = h then true else t.used i⟩

/-- `if si > 0 && si == anchor { … }`, the hash that a call which stopped after a match left out. -/
def resume (src : List Byte) (s : State) : State :=
  if 0 < s.si ∧ s.si = s.anchor then { s with t := s.t.put (blockHash (load64 src (s.si - 2))) (s.si - 2) } else s

variable (chunk : List Byte → Nat → Nat → State → Option State)

/-- `for si < sn && di >= 0 { … }`. `none` is `di < 0`. The first argument only shows Lean that it ends. -/
def loop (src : List Byte) (cap sn : Nat) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => if s.si < sn then (chunk src cap (min sn (s.si + 65536)) (resume src s)).bind (loop src cap sn n) else some s

/-- A block's first state, with an empty table. `used` is `inUse`: all false, or if it is nil, all true, for a table that `clear` has
filled with zeros. -/
def start (used : Bool) : State := ⟨[], 0, 0, ⟨fun _ => 0, fun _ => used⟩⟩

/-- `compressBlockCore`: from `minLarge` on, it first compresses `probeSize` bytes, and then may start again without `inUse`. -/
def core (src : List Byte) (cap : Nat) : Option State :=
  let sn := src.length - 14
  if 262144 ≤ src.length then
    (chunk src cap 2048 (resume src (start false))).bind fun s =>
      loop chunk src cap sn src.length (if s.si - s.anchor < 512 ∧ s.si < 4096 then start true else s)
  else loop chunk src cap sn src.length (start false)

/-- `for lLen -= 0xF; lLen >= 0xFF && di < len(dst); lLen -= 0xFF { … }`, and the byte after it. -/
def lastExt (cap : Nat) : Nat → List Byte → Nat → Option (List Byte)
  | 0, _, _ => none
  | n + 1, d, l =>
    if 255 ≤ l ∧ d.length < cap then lastExt cap n (d ++ [b 255]) (l - 255)
    else if cap ≤ d.length then none else some (d ++ [b l])

def compressBlock (src : List Byte) (cap : Nat) : Result :=
  let notCompressible : Bool := decide (cap < bound src.length)
  match (if 14 < src.length then core chunk src cap else some (start false)) with
  | none => .short
  | some s =>
    if notCompressible ∧ s.anchor = 0 then .incompressible else
    if cap ≤ s.out.length then .short else
    let l := src.length - s.anchor
    match (if l < 15 then some (s.out ++ [b (l * 16)]) else lastExt cap (l + 1) (s.out ++ [b 0xF0]) (l - 15)) with
    | none => .short
    | some d =>
      if notCompressible ∧ s.anchor ≤ d.length then .incompressible else
      if cap < d.length + src.length - s.anchor then .short else
      .block (d ++ src.drop s.anchor)

/-! ## Proofs -/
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

theorem blockHash_lt (x : Nat) : blockHash x < 65536 := Nat.mod_lt _ (by omega)

theorem resume_inv {src cap s} (h : Inv src cap s) : Inv src cap (resume src s) := by
  unfold resume; split
  · refine ⟨h.seqs, h.fits, h.anchor, fun i hi u => ?_⟩
    simp only [Table.put] at u ⊢
    split
    · have := Nat.mod_le (s.si - 2) 65536; omega
    · next e => rw [ite_eq_right e] at u; exact h.table i hi u
  · exact h
theorem resume_si {src s} : (resume src s).si = s.si := by unfold resume; split <;> rfl

variable {chunk}
theorem loop_ok (hc : ChunkOk chunk) {src cap sn} (hs : sn + 14 ≤ src.length) : ∀ n s, Inv src cap s → sn ≤ s.si + n →
    match loop chunk src cap sn n s with | some s' => Inv src cap s' | none => cap < bound src.length := by
  intro n
  induction n with
  | zero => intro s h _; exact h
  | succ n ih =>
    intro s h hn
    simp only [loop]
    by_cases lt : s.si < sn
    · rw [ite_eq_left lt]
      have := hc src cap (min sn (s.si + 65536)) (resume src s) (resume_inv h) (by rw [resume_si]; omega) (by omega)
      cases e : chunk src cap (min sn (s.si + 65536)) (resume src s) with
      | none => rw [e] at this; exact this
      | some s' => rw [e] at this; exact ih s' this.1 (by omega)
    · rw [ite_eq_right lt]; exact h

theorem start_inv {src cap u} : Inv src cap (start u) := ⟨.nil, Nat.zero_le _, Nat.le_refl _, fun _ _ _ => Nat.zero_le _⟩

theorem core_ok (hc : ChunkOk chunk) {src cap} (h : 14 < src.length) :
    match core chunk src cap with | some s' => Inv src cap s' | none => cap < bound src.length := by
  have go : ∀ s, Inv src cap s → _ := fun s i => loop_ok hc (sn := src.length - 14) (by omega) src.length s i (by omega)
  unfold core; dsimp only
  by_cases l : 262144 ≤ src.length
  · rw [ite_eq_left l]
    have := hc src cap 2048 (resume src (start false)) (resume_inv start_inv) (by rw [resume_si]; decide) (by omega)
    cases e : chunk src cap 2048 (resume src (start false)) with
    | none => rw [e] at this; exact this
    | some s => rw [e] at this; rw [Option.bind_some]; exact go _ (by split <;> first | exact start_inv | exact this.1)
  · rw [ite_eq_right l]; exact go _ start_inv

theorem lastExt_ok {cap} : ∀ n d l, l < n → d.length ≤ cap →
    match lastExt cap n d l with
    | some r => r = d ++ (List.replicate (l / 255) (b 255) ++ [b (l % 255)]) ∧ r.length ≤ cap
    | none => cap ≤ d.length + l / 255 := by
  intro n
  induction n with
  | zero => intro d l h; omega
  | succ n ih =>
    intro d l h hd
    simp only [lastExt]
    by_cases c : 255 ≤ l ∧ d.length < cap
    · rw [ite_eq_left c]
      have := ih (d ++ [b 255]) (l - 255) (by omega) (by simp; omega)
      have q : l / 255 = (l - 255) / 255 + 1 := by omega
      have r : l % 255 = (l - 255) % 255 := by omega
      cases e : lastExt cap n (d ++ [b 255]) (l - 255) with
      | some x => rw [e] at this; dsimp only at this ⊢; rw [q, r, List.replicate_succ]; simpa using this
      | none => rw [e] at this; simp only [List.length_append, List.length_singleton] at this; dsimp only; omega
    · rw [ite_eq_right c]
      by_cases c' : cap ≤ d.length
      · rw [ite_eq_left c']; dsimp only; omega
      · rw [ite_eq_right c']
        have : l < 255 := by omega
        dsimp only; rw [show l / 255 = 0 by omega, show l % 255 = l by omega]; simp; omega

/-- **If the assembly does its part, `CompressBlock` keeps its promise.** -/
theorem compressBlock_ok (hc : ChunkOk chunk) (src : List Byte) (cap : Nat) : Good src cap (compressBlock chunk src cap) := by
  unfold compressBlock
  dsimp only
  have core : match (if 14 < src.length then core chunk src cap else some (start false)) with
      | some s' => Inv src cap s' | none => cap < bound src.length := by
    by_cases h : 14 < src.length
    · rw [ite_eq_left h]; exact core_ok hc h
    · rw [ite_eq_right h]; exact start_inv
  revert core
  generalize (if 14 < src.length then _ else _ : Option State) = r
  intro core
  cases r with
  | some s =>
    dsimp only at core ⊢
    have hz := core.seqs.size; have hl := core.seqs.le; have hf := core.fits
    split
    · next c => simpa [Good] using c.1
    split
    · simp only [Good, bound]; omega
    have tail : match (if src.length - s.anchor < 15 then some (s.out ++ [b ((src.length - s.anchor) * 16)])
        else lastExt cap (src.length - s.anchor + 1) (s.out ++ [b 0xF0]) (src.length - s.anchor - 15)) with
        | some d => d ++ src.drop s.anchor = s.out ++ encLast (src.drop s.anchor) 0 ∧
            d.length = s.out.length + 1 + (ext (src.length - s.anchor)).length
        | none => cap < bound src.length := by
      by_cases h : src.length - s.anchor < 15
      · rw [ite_eq_left h]; dsimp only
        refine ⟨?_, by rw [ext_length, ite_eq_left h]; simp⟩
        simp only [encLast, List.length_drop, nib, ext, h, ite_true, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
        rw [show min (src.length - s.anchor) 15 = src.length - s.anchor by omega]
      · rw [ite_eq_right h]
        have t := lastExt_ok (cap := cap) (src.length - s.anchor + 1) (s.out ++ [b 0xF0]) (src.length - s.anchor - 15) (by omega)
          (by simp; omega)
        revert t
        generalize lastExt cap _ _ _ = r
        intro t
        cases r with
        | some d =>
          dsimp only at t ⊢; rw [t.1]
          refine ⟨?_, by rw [ext_length, ite_eq_right h]; simp; omega⟩
          simp only [encLast, List.length_drop, nib, ext, h, ite_false, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
          rw [show min (src.length - s.anchor) 15 = 15 by omega]
        | none => dsimp only at t ⊢; simp only [List.length_append, List.length_singleton] at t; simp only [bound]; omega
    revert tail
    generalize (if src.length - s.anchor < 15 then _ else _ : Option (List Byte)) = r
    intro tail
    cases r with
    | some d =>
      dsimp only at tail ⊢
      rw [ext_length] at tail
      split
      · next c => simpa [Good] using c.1
      split
      · simp only [Good, bound]; have := tail.2; split at this <;> omega
      · refine ⟨⟨_, _, core.seqs, tail.1⟩, ?_⟩
        rw [List.length_append, List.length_drop]; omega
    | none => exact tail
  | none => exact core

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

/-- `ChunkOk` can be met, if only by finding no matches. -/
example : ChunkOk fun _ _ stop s => some { s with si := stop } := fun _ _ _ _ h lt _ =>
  ⟨⟨h.seqs, h.fits, Nat.le_trans h.anchor (Nat.le_of_lt lt), fun i a b => Nat.le_trans (h.table i a b) (Nat.le_of_lt lt)⟩, Nat.le_refl _, by dsimp only; omega⟩

#print axioms compressBlock_ok
#print axioms Valid.decode
end Lz4.Enc
