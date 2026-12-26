import Lz4.TCB.Encode

/-! Independent statement of the format, written from lz4_Block_format.md, as an
ENCODING RELATION (which bytes represent which sequences), not as a decoder. -/
namespace Lz4.Block
theorem lengthExt_lt {s n r} (h : lengthExt s = some (n, r)) : r.length < s.length := by
  induction s generalizing n r with
  | nil => cases h
  | cons b s ih =>
    simp only [lengthExt] at h; split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨n', r'⟩, h, e⟩ := h; cases e; have := ih h; simp only [List.length_cons]; omega
    · cases h; simp
theorem length_le {k s n r} (h : length k s = some (n, r)) : r.length ≤ s.length := by
  unfold length at h; split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨n', r'⟩, h, e⟩ := h; cases e; exact Nat.le_of_lt (lengthExt_lt h)
  · cases h; exact Nat.le_refl _

/-- Every sequence consumes some of the block, so `decode` never runs out of fuel. -/
theorem sequence_lt {d cap s o s' o'} (h : sequence d cap s o = some (s', o')) : s'.length < s.length := by
  unfold sequence at h
  split at h
  · cases h
  · next t s =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨l, s1⟩, h1, h⟩ := h
    have a := length_le h1
    dsimp only at h; split at h
    · cases h
    · split at h
      · cases h; simp
      · cases h
      · next lo hi s2 e =>
        have b := congrArg List.length e
        simp only [List.length_drop, List.length_cons] at b
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨n, s3⟩, h2, h⟩ := h
        have c := length_le h2
        dsimp only at h; split at h
        · cases h
        · cases h; simp only [List.length_cons]; omega
end Lz4.Block

namespace Fmt
set_option linter.deprecated false
open Lz4.Block (Byte)

/-- `m` is a match: every byte of it equals the byte `off` positions earlier, where
positions run through dictionary, earlier output and `m` itself. -/
def IsMatch (dict out m : List Byte) (off : Nat) : Prop :=
  ∀ i, i < m.length → (dict ++ out ++ m)[dict.length + out.length + i]? =
                      (dict ++ out ++ m)[dict.length + out.length + i - off]?

/-- `enc` is a run of sequences with matches that takes the output from `out` to `fin`. -/
inductive Seqs (dict : List Byte) : List Byte → List Byte → List Byte → Prop
  | nil (out) : Seqs dict out [] out
  | cons {out lits m rest fin off} : 4 ≤ m.length → 1 ≤ off → off ≤ 65535 →
      off ≤ dict.length + (out ++ lits).length → IsMatch dict (out ++ lits) m off →
      Seqs dict (out ++ lits ++ m) rest fin →
      Seqs dict out (encSeq lits off m.length ++ rest) fin

/-- Block = sequences, then a last sequence of literals only. (End rules 2, 3 not included.) -/
def Block (dict block out : List Byte) : Prop :=
  ∃ enc pre lits low, low < 16 ∧ Seqs dict [] enc pre ∧ block = enc ++ encLast lits low ∧ out = pre ++ lits
/-- NOT in the format: at least one sequence, and the block stops right after a match. -/
def StopsAfterMatch (dict block out : List Byte) : Prop :=
  block ≠ [] ∧ Seqs dict [] block out

open Lz4.Block

theorem b_toNat {n} (h : n < 256) : (b n).toNat = n := by simp [b]; omega
theorem b_of (x : Byte) : b x.toNat = x := by simp [b]

theorem lengthExt_enc (k r rest) (h : r < 255) :
    lengthExt (List.replicate k (b 255) ++ (b r :: rest)) = some (255*k + r, rest) := by
  induction k with
  | zero => simp [lengthExt, b_toNat (show r < 256 by omega)]; omega
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, lengthExt, b_toNat (show 255 < 256 by omega), if_true, ih]
    simp; omega

theorem lengthExt_inv {s n r} (h : lengthExt s = some (n, r)) :
    s = List.replicate (n/255) (b 255) ++ (b (n%255) :: r) := by
  induction s generalizing n r with
  | nil => cases h
  | cons x s ih =>
    simp only [lengthExt] at h; split at h
    · next hx =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨n', r'⟩, h, e⟩ := h; cases e
      have := ih h
      have e1 : (255 + n')/255 = n'/255 + 1 := by omega
      have e2 : (255 + n')%255 = n'%255 := by omega
      rw [e1, e2, List.replicate_succ, List.cons_append, ← this, ← hx, b_of]
    · next hx =>
      cases h
      have := x.isLt
      have e1 : x.toNat/255 = 0 := by omega
      have e2 : x.toNat%255 = x.toNat := by omega
      rw [e1, e2, b_of]; simp

theorem length_enc (n rest) : length (nib n) (ext n ++ rest) = some (n, rest) := by
  unfold length nib ext
  by_cases h : n < 15
  · have : min n 15 = n := by omega
    simp [h, this]; omega
  · have : min n 15 = 15 := by omega
    simp only [h, this, if_true, if_false, List.append_assoc, List.cons_append, List.nil_append]
    rw [lengthExt_enc _ _ _ (Nat.mod_lt _ (by omega))]
    simp; omega

theorem length_inv {k s n r} (hk : k ≤ 15) (h : length k s = some (n, r)) : k = nib n ∧ s = ext n ++ r := by
  unfold length at h; split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨n', r'⟩, h, e⟩ := h; cases e
    have := lengthExt_inv h
    refine ⟨by unfold nib; omega, ?_⟩
    unfold ext
    have a : ¬ (15 + n' < 15) := by omega
    have c : 15 + n' - 15 = n' := by omega
    simp only [a, if_false, c, List.append_assoc, List.cons_append, List.nil_append]; exact this
  · cases h
    refine ⟨by unfold nib; omega, ?_⟩
    have : k < 15 := by omega
    simp [ext, this]

/-- Peeling one byte off a match. -/
theorem isMatch_cons {dict out c m off} (h1 : 1 ≤ off) (h2 : off ≤ dict.length + out.length) :
    IsMatch dict out (c :: m) off ↔
      c = (dict ++ out).getD ((dict ++ out).length - off) 0 ∧ IsMatch dict (out ++ [c]) m off := by
  have e : dict ++ out ++ c :: m = dict ++ (out ++ [c]) ++ m := by simp
  have hd : (dict ++ out).length - off < (dict ++ out).length := by simp; omega
  have h0 : (dict ++ out ++ c :: m)[dict.length + out.length + 0]? = some c := by
    rw [List.getElem?_append_right (by simp)]; simp
  have h0' : (dict ++ out ++ c :: m)[dict.length + out.length + 0 - off]? =
      some ((dict ++ out).getD ((dict ++ out).length - off) 0) := by
    rw [List.getElem?_append_left (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [show dict.length + out.length + 0 - off = (dict ++ out).length - off by simp]
    rw [List.getElem?_eq_getElem hd]; rfl
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 (by simp); rw [h0, h0'] at this; exact Option.some.inj this
    · intro i hi
      have := h (i+1) (by simp; omega)
      rw [e] at this
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      rw [show dict.length + (out.length + (0+1)) + i = dict.length + out.length + (i+1) by omega]
      exact this
  · rintro ⟨hc, h⟩ i hi
    cases i with
    | zero => rw [h0, h0', ← hc]
    | succ i =>
      have := h i (by simp at hi; omega)
      rw [e]
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      rw [show dict.length + (out.length + (0+1)) + i = dict.length + out.length + (i+1) by omega] at this
      exact this

theorem copyMatch_enc {dict off} (h1 : 1 ≤ off) : ∀ m out, off ≤ dict.length + out.length →
    IsMatch dict out m off → copyMatch dict off m.length out = out ++ m := by
  intro m
  induction m with
  | nil => intro out _ _; simp [copyMatch]
  | cons c m ih =>
    intro out h2 h
    obtain ⟨hc, h⟩ := (isMatch_cons h1 h2).1 h
    simp only [List.length_cons, copyMatch]
    rw [← hc, ih (out ++ [c]) (by simp; omega) h]; simp

theorem copyMatch_inv {dict off} (h1 : 1 ≤ off) : ∀ n out, off ≤ dict.length + out.length →
    ∃ m, m.length = n ∧ copyMatch dict off n out = out ++ m ∧ IsMatch dict out m off := by
  intro n
  induction n with
  | zero => intro out _; exact ⟨[], rfl, by simp [copyMatch], fun i hi => by simp at hi⟩
  | succ n ih =>
    intro out h2
    obtain ⟨m, hl, hc, hm⟩ := ih (out ++ [(dict ++ out).getD ((dict ++ out).length - off) 0]) (by simp; omega)
    refine ⟨(dict ++ out).getD ((dict ++ out).length - off) 0 :: m, by simp [hl], ?_, ?_⟩
    · simp only [copyMatch]; rw [hc]; simp
    · exact (isMatch_cons h1 h2).2 ⟨rfl, hm⟩

theorem nib_le (n) : nib n ≤ 15 := by unfold nib; omega
theorem tok_hi {n low} (h : low < 16) : (b (nib n * 16 + low)).toNat / 16 = nib n := by
  have := nib_le n; rw [b_toNat (by omega)]; omega
theorem tok_lo {n low} (h : low < 16) : (b (nib n * 16 + low)).toNat % 16 = low := by
  have := nib_le n; rw [b_toNat (by omega)]; omega

theorem sequence_last {dict cap out lits low} (hl : low < 16) (hc : (out ++ lits).length ≤ cap) :
    sequence dict cap (encLast lits low) out = some ([], out ++ lits) := by
  simp only [List.length_append] at hc
  simp only [sequence, encLast, tok_hi hl, length_enc, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg (by omega)]; simp

theorem sequence_match {dict cap out lits m off rest} (h4 : 4 ≤ m.length) (h1 : 1 ≤ off)
    (h6 : off ≤ 65535) (h2 : off ≤ dict.length + (out ++ lits).length)
    (hm : IsMatch dict (out ++ lits) m off) (hc : (out ++ lits ++ m).length ≤ cap) :
    sequence dict cap (encSeq lits off m.length ++ rest) out = some (rest, out ++ lits ++ m) := by
  have hn := nib_le (m.length - 4)
  simp only [List.length_append] at hc h2
  simp only [sequence, encSeq, List.cons_append, List.append_assoc, tok_hi (show nib (m.length-4) < 16 by omega),
    length_enc, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg (by simp; omega)]
  simp only [List.drop_left, List.take_left, tok_lo (show nib (m.length-4) < 16 by omega), length_enc, Option.bind_some]
  have eo : (b (off%256)).toNat + 256 * (b (off/256)).toNat = off := by
    rw [b_toNat (by omega), b_toNat (by omega)]; omega
  rw [eo, show m.length - 4 + 4 = m.length by omega]
  rw [if_neg (by simp only [List.length_append]; omega)]
  rw [copyMatch_enc h1 m (out ++ lits) (by simp only [List.length_append]; omega) hm]; simp

theorem sequence_inv {dict cap s out s' o'} (h : sequence dict cap s out = some (s', o')) :
    o'.length ≤ cap ∧
    ((∃ lits low, low < 16 ∧ s = encLast lits low ∧ s' = [] ∧ o' = out ++ lits) ∨
     (∃ lits off m, 4 ≤ m.length ∧ 1 ≤ off ∧ off ≤ 65535 ∧ off ≤ dict.length + (out ++ lits).length ∧
        IsMatch dict (out ++ lits) m off ∧ s = encSeq lits off m.length ++ s' ∧ o' = out ++ lits ++ m)) := by
  unfold sequence at h
  split at h
  · cases h
  · next t s =>
    have ht := t.isLt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨l, s1⟩, hl, h⟩ := h
    obtain ⟨k1, e1⟩ := length_inv (by omega) hl
    dsimp only at h; split at h
    · cases h
    · next hcap =>
      have tl : (s1.take l).length = l := by simp; omega
      have es : s1 = s1.take l ++ s1.drop l := (List.take_append_drop l s1).symm
      split at h
      · next hd =>
        cases h
        refine ⟨by simp only [List.length_append, tl]; omega, .inl ⟨s1.take l, t.toNat % 16, by omega, ?_, rfl, rfl⟩⟩
        unfold encLast
        rw [tl, ← k1, show t.toNat/16*16 + t.toNat%16 = t.toNat by omega, b_of, e1]
        rw [hd, List.append_nil] at es; rw [← es]
      · cases h
      · next lo hi s2 hd =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨n, s3⟩, hn, h⟩ := h
        obtain ⟨k2, e2⟩ := length_inv (by omega) hn
        dsimp only at h; split at h
        · cases h
        · next hoff =>
          have a := lo.isLt; have c := hi.isLt
          have h1 : 1 ≤ lo.toNat + 256*hi.toNat := by omega
          have h2 : lo.toNat + 256*hi.toNat ≤ dict.length + (out ++ s1.take l).length := by omega
          obtain ⟨m, ml, mc, mm⟩ := copyMatch_inv h1 (n+4) (out ++ s1.take l) h2
          rw [mc] at h; cases h
          refine ⟨by simp only [List.length_append] at *; omega,
            .inr ⟨s1.take l, lo.toNat + 256*hi.toNat, m, by omega, h1, by omega, h2, mm, ?_, rfl⟩⟩
          unfold encSeq
          rw [tl, ml, show n + 4 - 4 = n by omega, ← k1, ← k2,
            show t.toNat/16*16 + t.toNat%16 = t.toNat by omega, b_of,
            show (lo.toNat + 256*hi.toNat)%256 = lo.toNat by omega,
            show (lo.toNat + 256*hi.toNat)/256 = hi.toNat by omega, b_of, b_of]
          rw [e1]; simp only [List.cons_append, List.append_assoc]
          rw [← e2, ← hd, ← es]

theorem Seqs.mono {dict out enc fin} (h : Seqs dict out enc fin) : out.length ≤ fin.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ _ ih => simp only [List.length_append] at ih; omega

theorem encSeq_ne (l o m) : 0 < (encSeq l o m).length := by simp [encSeq]

theorem sequences_enc {dict cap out enc fin} (h : Seqs dict out enc fin) (hc : fin.length ≤ cap) (tail) :
    ∀ f, (enc ++ tail).length ≤ f → ∃ f', tail.length ≤ f' ∧
      sequences dict cap f (enc ++ tail) out = sequences dict cap f' tail fin := by
  induction h with
  | nil => intro f hf; exact ⟨f, by simpa using hf, by simp⟩
  | @cons out lits m rest fin off h4 h1 h6 h2 hm hs ih =>
    intro f hf
    have := encSeq_ne lits off m.length
    simp only [List.length_append] at hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨f', hf', e⟩ := ih hc f (by simp only [List.length_append]; omega)
    refine ⟨f', hf', ?_⟩
    rw [← e, List.append_assoc]
    have mono := hs.mono
    have hq := sequence_match (dict := dict) (cap := cap) (rest := rest ++ tail) h4 h1 h6 h2 hm (by omega)
    have : ∃ t s, encSeq lits off m.length ++ (rest ++ tail) = t :: s := ⟨_, _, rfl⟩
    obtain ⟨t, s, hts⟩ := this
    rw [hts] at hq ⊢
    simp only [sequences, hq, Option.bind_some]

theorem sequences_inv {dict cap} : ∀ f s out fin, sequences dict cap f s out = some fin → out.length ≤ cap →
    fin.length ≤ cap ∧ (Seqs dict out s fin ∨
      ∃ enc pre lits low, low < 16 ∧ Seqs dict out enc pre ∧ s = enc ++ encLast lits low ∧ fin = pre ++ lits) := by
  intro f
  induction f with
  | zero =>
    intro s out fin h hc
    cases s with
    | nil => simp only [sequences] at h; cases h; exact ⟨hc, .inl (.nil _)⟩
    | cons => simp [sequences] at h
  | succ f ih =>
    intro s out fin h hc
    cases s with
    | nil => simp only [sequences] at h; cases h; exact ⟨hc, .inl (.nil _)⟩
    | cons t s =>
      simp only [sequences, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s', o'⟩, hq, h⟩ := h
      obtain ⟨hc', hq⟩ := sequence_inv hq
      obtain ⟨hf, hr⟩ := ih _ _ _ h hc'
      refine ⟨hf, ?_⟩
      rcases hq with ⟨lits, low, hl, e, rfl, rfl⟩ | ⟨lits, off, m, h4, h1, h6, h2, hm, e, rfl⟩
      · right
        have : sequences dict cap f [] (out ++ lits) = some (out ++ lits) := by cases f <;> rfl
        rw [this] at h; cases h
        exact ⟨[], out, lits, low, hl, .nil _, by simpa using e, rfl⟩
      · dsimp only at hr
        rcases hr with hr | ⟨enc, pre, l2, low, hl, hs, e2, e3⟩
        · left; rw [e]; exact .cons h4 h1 h6 h2 hm hr
        · right
          exact ⟨_, pre, l2, low, hl, .cons h4 h1 h6 h2 hm hs, by rw [e, e2, List.append_assoc], e3⟩

/-- MAIN: exactly what the spec accepts, for every dictionary, capacity, block and output. -/
theorem decode_iff (dict : List Byte) (cap : Nat) (block out : List Byte) :
    decode dict cap block = some out ↔
      out.length ≤ cap ∧ (Block dict block out ∨ StopsAfterMatch dict block out) := by
  unfold decode
  constructor
  · intro h
    split at h
    · cases h
    · next hne =>
      obtain ⟨hc, h⟩ := sequences_inv _ _ _ _ h (Nat.zero_le _)
      exact ⟨hc, h.elim (fun h => .inr ⟨hne, h⟩) .inl⟩
  · rintro ⟨hc, ⟨enc, pre, lits, low, hl, hs, rfl, rfl⟩ | ⟨hne, hs⟩⟩
    · have hp : 0 < (encLast lits low).length := by simp [encLast]
      rw [if_neg (by intro h; have := congrArg List.length h; simp only [List.length_append, List.length_nil] at this; omega)]
      obtain ⟨f', hf', e⟩ := sequences_enc (cap := cap) hs (by simp only [List.length_append] at hc; omega) (encLast lits low) _ (Nat.le_refl _)
      rw [e]
      obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
      have hq := sequence_last (dict := dict) (cap := cap) (out := pre) (lits := lits) hl hc
      obtain ⟨t, s, hts⟩ : ∃ t s, encLast lits low = t :: s := ⟨_, _, rfl⟩
      rw [hts] at hq ⊢
      simp only [sequences, hq, Option.bind_some]
    · rw [if_neg hne]
      obtain ⟨f', _, e⟩ := sequences_enc (cap := cap) hs hc [] block.length (by simp)
      rw [List.append_nil] at e; rw [e]
      cases f' <;> rfl

/-- Every format block is accepted with the right bytes when they fit. -/
theorem valid_accepted {dict cap block out} (h : Block dict block out) (hc : out.length ≤ cap) :
    decode dict cap block = some out := (decode_iff ..).2 ⟨hc, .inl h⟩
/-- A block has at most one meaning. -/
theorem Block.unique {dict block o1 o2} (h1 : Block dict block o1) (h2 : Block dict block o2) : o1 = o2 := by
  have a := valid_accepted (cap := max o1.length o2.length) h1 (by omega)
  rw [valid_accepted h2 (by omega)] at a; exact (Option.some.inj a).symm
/-- Rejection means: no reading of the block fits, neither per format nor stopping after a match. -/
theorem decode_none {dict cap block} (h : decode dict cap block = none) :
    ∀ out, out.length ≤ cap → ¬ Block dict block out ∧ ¬ StopsAfterMatch dict block out := by
  intro out hc
  constructor <;> intro hb
  · rw [(decode_iff dict cap block out).2 ⟨hc, .inl hb⟩] at h; cases h
  · rw [(decode_iff dict cap block out).2 ⟨hc, .inr hb⟩] at h; cases h

/-- Zero bytes is not a block, whatever the output. -/
theorem no_empty_block : ∀ d o, ¬ Block d [] o := by
  rintro d o ⟨enc, pre, lits, low, _, _, e, _⟩
  have := congrArg List.length e; simp [encLast] at this

end Fmt
