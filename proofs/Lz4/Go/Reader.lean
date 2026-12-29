import Lz4.Go.Descriptor
/-! # `Reader` accepts the `.lz4` files, and nothing else

`Reads` of `Lz4/TCB/Reader.lean` is what the code that does the I/O does with a `parser`. -/
open Go2Lean Std.WP
open Fmt (le le4 le_length le_mod Desc Frames Blocks Apart)
open Bridge (bytes bytes_len)
open Lz4.Block (Byte)
namespace internal.lz4stream
variable {dict seen file out : List Byte} {p q : parser} {x : UInt32}

/-! ### Numbers -/
theorem size_of (x : UInt32) : (sizeOf x).toInt = (x.toNat % 2 ^ 31 : Nat) := by
  have e : (x &&& 0x7FFFFFFF).toNat = x.toNat % 2 ^ 31 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  show (Int64.ofInt ((x &&& 0x7FFFFFFF).toNat : Int)).toInt = _
  rw [e, Int64.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem low_size {n : Nat} {s : UInt64} (h : s = .ofNat n) : (conv s : UInt32).toNat = n % 2 ^ 32 := by
  subst h; show (UInt32.ofInt ((UInt64.ofNat n).toNat : Int)).toNat = _
  simp [UInt32.ofInt]; omega
theorem le_low {n : Nat} {s : UInt64} (h : s = .ofNat n) : le 4 (conv s : UInt32).toNat = le 4 n := by rw [low_size h]; exact le_mod 4 n
theorem skip_iff (x : UInt32) : x >>> 4 = 25481893 ↔ ∃ k, k < 16 ∧ x.toNat = 0x184D2A50 + k := by
  rw [← UInt32.toNat_inj, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show x.toNat / 16 = 25481893 ↔ _
  constructor
  · intro h; exact ⟨x.toNat - 0x184D2A50, by omega, by omega⟩
  · rintro ⟨k, _, _⟩; omega
theorem num {x y : UInt32} : x = y ↔ x.toNat = y.toNat := UInt32.toNat_inj.symm
theorem of_nat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by simpa using Nat.mod_eq_of_lt h
theorem add_size {s : UInt64} {a b : List Byte} (h : s = .ofNat a.length) : s + .ofNat b.length = .ofNat (a ++ b).length := by rw [h, List.length_append, UInt64.ofNat_add]

theorem stands_iff {data new : List Byte} : Stands dict seen p data new ↔ new.length ≤ room p ∧
    if p.word.toNat < 2 ^ 31 ∧ data ≠ [] then Fmt.Reading (if p.legacy then [] else if linked p then dict ++ seen else dict) data new else new = data := by
  unfold Stands; split
  · exact Fmt.decode_iff ..
  · exact And.comm

/-! ### Where the parser is -/
abbrev desc (p : parser) : Desc := descOf p.Descriptor.Flags.toNat p.Descriptor.ContentSize.toNat p.Descriptor.DictID.toNat
/-- In a legacy frame, after `seen`. -/
structure InLegacy (p : parser) (seen : List Byte) : Prop where
  legacy : p.legacy = true
  flags : p.Descriptor.Flags = 0
  most : p.most = 8421520
  size : p.size = .ofNat seen.length
/-- In a frame with this descriptor, after `seen`. -/
structure InFrame (p : parser) (d : Desc) (seen : List Byte) : Prop where
  legacy : p.legacy = false
  desc : desc p = d
  ok : d.Ok
  most : p.most.toInt = d.max
  size : p.size = .ofNat seen.length

/-! ### The descriptor -/
theorem descriptor_goes {b : Slice UInt8} {f : UInt16} {n : Int64} {w w' : World} (hf : (bytes b).take 2 = le 2 f.toNat) (hn : DescriptorFlags.descriptorLen' f = .ok n)
    (hb : (b.data.size : Int) = n.toInt) (h : parser.descriptor (some p) b w = .ok ((none, some q), w')) : Took (bytes b) q := by
  obtain ⟨r, e, q', h1, h2, _⟩ := GoIO.ok_of_triple (P := True) (descriptor_spec (p := p) hf hn hb) trivial w
  have : r = (none, some q) := by
    have : (parser.descriptor (some p) b).run' w = .ok (none, some q) := by show (fun p => p.1) <$> parser.descriptor (some p) b w = _; rw [h]; rfl
    rw [this] at e; exact (Except.ok.inj e).symm
  subst this; cases h1; exact h2 rfl
/-- The parser accepts every descriptor. -/
theorem descriptor_takes {d : Desc} (o : d.Ok) (p : parser) : ∃ (b : Slice UInt8) (f : UInt16) (n : Int64) (w w' : World) (q : parser),
    bytes b = d.fields ++ [Fmt.b (Fmt.xxh32 d.fields / 256)] ∧ (bytes b).take 2 = le 2 f.toNat ∧ DescriptorFlags.descriptorLen' f = .ok n ∧ (b.data.size : Int) = n.toInt ∧
    parser.descriptor (some p) b w = .ok ((none, some q), w') ∧ q.next = 3 ∧ InFrame q d [] := by
  let l := d.fields ++ [Fmt.b (Fmt.xxh32 d.fields / 256)]
  have u : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have ll : l.length = 3 + 8 * d.size.isSome.toNat + 4 * d.dictID.isSome.toNat := by
    simp only [l, Desc.fields, List.length_append, List.length_cons, List.length_nil]
    cases d.size <;> cases d.dictID <;> simp [le_length]
  have := u (!d.linked); have := u d.blockSums; have := u d.contentSum; have := u d.size.isSome; have := u d.dictID.isSome
  obtain ⟨_, _, m1, m2⟩ := id o
  have hz : (l.map UInt8.ofBitVec).length < 2 ^ 63 := by rw [List.length_map]; omega
  have hl : bytes (Slice.ofList (l.map UInt8.ofBitVec) hz) = l := by
    rw [bytes, Slice.ofList_data_toList, List.map_map]; exact List.map_id _
  have ff : d.flg = 64 + 32 * (!d.linked).toNat + 16 * d.blockSums.toNat + 8 * d.size.isSome.toNat + 4 * d.contentSum.toNat + d.dictID.isSome.toNat := rfl
  have hF : (UInt16.ofNat (d.flg + 4096 * d.maxCode)).toNat = d.flg + 4096 * d.maxCode := by simp; omega
  have ht : (bytes (Slice.ofList (l.map UInt8.ofBitVec) hz)).take 2 = le 2 (UInt16.ofNat (d.flg + 4096 * d.maxCode)).toNat := by
    rw [hl, hF]
    show [Fmt.b d.flg, Fmt.b (16 * d.maxCode)] = [Fmt.b _, Fmt.b _]
    congr 1
    · apply BitVec.eq_of_toNat_eq; simp only [Fmt.b, BitVec.toNat_ofNat]; omega
    · congr 1; apply BitVec.eq_of_toNat_eq; simp only [Fmt.b, BitVec.toNat_ofNat]; omega
  have ⟨n, hn⟩ : ∃ n, DescriptorFlags.descriptorLen' (UInt16.ofNat (d.flg + 4096 * d.maxCode)) = .ok n := by
    unfold DescriptorFlags.descriptorLen' DescriptorFlags.Size DescriptorFlags.DictID
    generalize UInt16.ofNat _ = f
    by_cases h1 : (f >>> 3) &&& 1 = 0 <;> by_cases h2 : f &&& 1 = 0 <;> simp [h1, h2, bind, Except.bind, pure, Except.pure]
  have hs : ((Slice.ofList (l.map UInt8.ofBitVec) hz).data.size : Int) = n.toInt := by
    rw [len_eq hn, hF, ← bytes_len, hl, ll]; omega
  obtain ⟨r, e, q, h1, h2, h3⟩ := GoIO.ok_of_triple (P := True) (descriptor_spec (p := p) ht hn hs) trivial default
  have e' : ∃ w', parser.descriptor (some p) (Slice.ofList (l.map UInt8.ofBitVec) hz) default = .ok (r, w') := by
    have e : (fun p => p.1) <$> parser.descriptor (some p) (Slice.ofList (l.map UInt8.ofBitVec) hz) default = .ok r := e
    cases c : parser.descriptor (some p) (Slice.ofList (l.map UInt8.ofBitVec) hz) default with
    | error _ => rw [c] at e; cases e
    | ok v => rw [c] at e; cases e; exact ⟨v.2, rfl⟩
  obtain ⟨w', e'⟩ := e'
  have r1 : r.1 = none := Classical.byContradiction fun c => h3 c d ⟨o, hl⟩
  have t := h2 r1
  have ed : desc q = d := by
    have a := t.sealed.2; rw [hl] at a
    exact (Desc.fields_inj t.sealed.1 o a.symm).1
  refine ⟨_, _, n, default, w', q, hl, ht, hn, hs, by rw [e', ← h1, ← r1], t.next, t.legacy, ed, o, ?_, by rw [t.size]; rfl⟩
  rw [t.most, ← ed]; rfl

/-! ### What is accepted is a file -/
/-- What can follow `seen` in a frame. -/
def Rest (d : Desc) (dict seen file out : List Byte) : Prop := ∃ enc fin file' out', Blocks d dict seen enc fin ∧ (∀ n ∈ d.size, n = fin.length ∨ n = 0) ∧
  file = enc ++ (le 4 0 ++ (d.outSum fin ++ file')) ∧ seen ++ out = fin ++ out' ∧ Frames True dict none file' out'
/-- What `file` and `out` are, by what comes next. -/
structure Means (dict : List Byte) (p : parser) (seen file out : List Byte) : Prop where
  magic : p.next = 0 → Frames True dict none file out
  skip : p.next = 1 → ∃ data file', data.length < 2 ^ 32 ∧ file = le 4 data.length ++ (data ++ file') ∧ Frames True dict none file' out
  descriptor : p.next = 2 → ∃ f new file' out', Fmt.Frame dict (le 4 0x184D2204 ++ f) new ∧ file = f ++ file' ∧ out = new ++ out' ∧ Frames True dict none file' out'
  legacy : p.next = 3 → InLegacy p seen → Frames True dict (some seen.length) file out
  block : p.next = 3 → ∀ d, InFrame p d seen → Rest d dict seen file out
  peek : p.next = 4 → InLegacy p seen → Frames True dict (some seen.length) (le 4 seen.length ++ file) out
  legacyData : p.next = 5 → InLegacy p seen → p.length = sizeOf p.word → p.length ≤ p.most → (p.word.toNat % 2 ^ 31 = 0 → seen.length % 2 ^ 32 ≠ p.word.toNat) →
    Frames True dict (some seen.length) (le 4 p.word.toNat ++ file) out
  data : p.next = 5 → ∀ d, InFrame p d seen → p.length = sizeOf p.word → p.length ≤ p.most → p.word ≠ 0 → Rest d dict seen (le 4 p.word.toNat ++ file) out
  «end» : p.next = 6 → ∀ d, InFrame p d seen → Rest d dict seen (le 4 0 ++ file) out
/-- Of these, those that are not about what comes next are true. -/
macro "means " h:term : tactic => `(tactic| (constructor <;> intro n_ <;> first | exact absurd ($h ▸ n_ : (_ : UInt8) = _) (by decide) | skip))

/-- A magic number other than a legacy frame's, and what follows. -/
theorem Means.after {s : Option Nat} (m : Means dict q seen file out) (h : x = 407708164 ∧ q.next = 2 ∨ x >>> 4 = 25481893 ∧ q.next = 1) (a : Apart s x.toNat) :
    Frames True dict s (le 4 x.toNat ++ file) out := by
  rcases h with ⟨rfl, h⟩ | ⟨h', h⟩
  · obtain ⟨f, new, file', out', f1, rfl, rfl, r⟩ := m.descriptor h
    rw [← List.append_assoc]; exact .frame f1 (fun _ => a) r
  · obtain ⟨k, k1, k2⟩ := (skip_iff x).1 h'
    obtain ⟨data, file', l, rfl, r⟩ := m.skip h
    rw [k2] at a ⊢; exact .skippable k1 l (fun _ => a) r
theorem Reads.means (h : Reads dict p seen file out) : seen.length + out.length < 2 ^ 64 → Means dict p seen file out := by
  induction h with
  | @stop p seen m n4 =>
    intro _
    rw [mayEnd_eq] at m
    have m := of_decide_eq_true (Except.ok.inj m)
    constructor <;> intro n
    · exact .nil
    · rw [n] at m; revert m; simp
    · rw [n] at m; revert m; simp
    · intro _; exact .nil
    · intro d f; rw [n, f.legacy] at m; revert m; simp
    · exact absurd n n4
    · rw [n] at m; revert m; simp
    · rw [n] at m; revert m; simp
    · rw [n] at m; revert m; simp
  | @magic p q seen x file out n g _ ih =>
    intro l
    have ih := ih (by simp; omega)
    means n
    rcases magic_eq.1 g with ⟨e, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, rfl⟩
    · exact ih.after (.inl ⟨e, rfl⟩) (by intro _ h; cases h)
    · exact .legacy (ih.legacy rfl ⟨rfl, rfl, rfl, rfl⟩)
    · exact ih.after (.inr ⟨e, rfl⟩) (by intro _ h; cases h)
  | @skip p q seen data file out n l g _ ih =>
    intro l'
    have ih := ih (by simp; omega)
    means n
    rw [skipped_eq] at g; cases g
    exact ⟨data, file, l, rfl, ih.magic rfl⟩
  | @descriptor p q seen b f n w w' file out e hf hn hb g _ ih =>
    intro l
    have ih := ih (by simp; omega)
    means e
    have t := descriptor_goes hf hn hb g
    obtain ⟨o, e'⟩ := t.sealed
    obtain ⟨enc, fin, file', out', b1, b2, rfl, b4, r⟩ := ih.block t.next (desc q) ⟨t.legacy, rfl, o, t.most, by rw [t.size]; rfl⟩
    refine ⟨bytes b ++ (enc ++ (le 4 0 ++ (desc q).outSum fin)), fin, file', out', ⟨desc q, enc, o, b1, b2, ?_⟩, by simp only [List.append_assoc], b4, r⟩
    show _ = le 4 0x184D2204 ++ _ ++ _
    rw [List.append_assoc]; exact congrArg _ (congrArg (· ++ _) e')
  | @block p q seen x file out n g _ ih =>
    intro l
    have ih := ih l
    means n
    · intro il
      rw [block_eq, il.legacy] at g
      simp only [ite_true] at g
      split at g
      · next h => subst h g; exact .legacy (s := some seen.length) (ih.legacy n il)
      split at g
      · next h => subst g; rw [h, le_low il.size]; exact ih.peek rfl ⟨rfl, il.2, il.3, il.4⟩
      next h1 h2 =>
      have a : Apart (some seen.length) x.toNat := by
        intro n h; cases h; rw [← low_size il.size]; exact fun h => h2 (num.2 h.symm)
      split at g
      · next h3 =>
        rcases magic_eq.1 g with ⟨e, rfl⟩ | ⟨e, _⟩ | ⟨e, rfl⟩
        · exact ih.after (.inl ⟨e, rfl⟩) a
        · exact absurd e h1
        · exact ih.after (.inr ⟨e, rfl⟩) a
      · obtain ⟨g', rfl⟩ := data_eq.1 g
        exact ih.legacyData rfl ⟨il.1, il.2, il.3, il.4⟩ rfl g' fun _ => a _ rfl
    · intro d f
      rw [block_eq, f.legacy] at g
      simp only [Bool.false_eq_true, ite_false] at g
      split at g
      · next h => subst h g; exact ih.end rfl d ⟨rfl, f.2, f.3, f.4, f.5⟩
      · next h => obtain ⟨g', rfl⟩ := data_eq.1 g; exact ih.data rfl d ⟨f.1, f.2, f.3, f.4, f.5⟩ rfl g' h
  | @image p q seen out n g _ ih =>
    intro l
    have ih := ih (by simp; omega)
    means n
    intro il
    cases peek_false.1 g
    have : out = [] := ((ih.magic rfl).mono False.elim).none_left
    subst this; rw [List.append_nil]; exact .size
  | @peek p q seen file out n _ g _ ih =>
    intro l
    have ih := ih l
    means n
    intro il
    obtain ⟨g0, g⟩ := peek_true.1 g
    obtain ⟨g', rfl⟩ := data_eq.1 g
    rw [← le_low il.size]
    refine ih.legacyData rfl ⟨il.1, il.2, il.3, il.4⟩ rfl g' fun h => absurd ?_ g0
    exact Int64.toInt_inj.1 (by rw [size_of]; exact congrArg _ h)
  | @data p q seen data new file out n e1 st g _ ih =>
    intro l
    rw [dataRead_eq] at g; cases g
    have ih := ih (by rw [List.length_append]; simp only [List.length_append] at l; omega)
    obtain ⟨st1, st2⟩ := stands_iff.1 st
    have wl := UInt32.toNat_lt p.word
    means n
    · intro il h1 h2 h3
      have e2 : data.length = p.word.toNat % 2 ^ 31 := by have := size_of p.word; rw [← h1] at this; omega
      have b0 : blockSums p = false := by simp [blockSums, il.flags]
      have r := ih.legacy rfl ⟨il.1, il.2, il.3, add_size il.size⟩
      rw [List.length_append] at r
      have lm : data.length ≤ 8421520 := by rw [il.most] at h2; have := Int64.le_iff_toInt_le.1 h2; have : (8421520 : Int64).toInt = 8421520 := rfl; omega
      simp only [room, il.legacy, ite_true] at st1 st2
      simp only [b0, Bool.false_eq_true, ite_false, List.nil_append]
      by_cases z : data = []
      · subst z; simp only [ne_eq, not_true_eq_false, and_false, ite_false] at st2; subst st2
        have e2 : p.word.toNat % 2 ^ 31 = 0 := e2.symm
        exact .empty (by omega) (h3 e2) r
      · by_cases c : p.word.toNat < 2 ^ 31
        · simp only [c, z, ne_eq, not_false_eq_true, and_self, ite_true] at st2
          rw [show p.word.toNat = data.length by omega]
          exact .compressed st2 lm st1 r
        · simp only [c, false_and, ite_false] at st2; subst st2
          have := List.length_pos_iff.2 z
          rw [show p.word.toNat = 2 ^ 31 + new.length by omega]
          exact .uncompressed this st1 r
    · intro d f h1 h2 h3
      have e2 : data.length = p.word.toNat % 2 ^ 31 := by have := size_of p.word; rw [← h1] at this; omega
      have lm : data.length ≤ d.max := by have := Int64.le_iff_toInt_le.1 h2; have := f.most; omega
      have w0 : p.word.toNat ≠ 0 := fun h => h3 (num.2 h)
      obtain ⟨enc, fin, file', out', b1, b2, rfl, b4, r⟩ := ih.block rfl d ⟨f.1, f.2, f.3, f.4, add_size f.size⟩
      have hr : room p = d.max := by simp only [room, f.legacy, ← f.desc]; rfl
      have hs : (if blockSums p then le 4 (Fmt.xxh32 data) else []) = d.blockSum data := by rw [← f.desc]; rfl
      have hw : (if linked p then dict ++ seen else dict) = d.window dict seen := by rw [← f.desc]; rfl
      rw [hr] at st1
      simp only [f.legacy, Bool.false_eq_true, ite_false, hw] at st2
      rw [hs]
      refine ⟨le 4 p.word.toNat ++ (data ++ (d.blockSum data ++ enc)), fin, file', out', ?_, b2, by simp only [List.append_assoc], by rw [← b4, List.append_assoc], r⟩
      by_cases c : p.word.toNat < 2 ^ 31
      · have z : data ≠ [] := by intro z; subst z; simp at e2; omega
        simp only [c, z, ne_eq, not_false_eq_true, and_self, ite_true] at st2
        rw [show p.word.toNat = data.length by omega]
        exact .compressed st2 lm st1 b1
      · simp only [c, false_and, ite_false] at st2; subst st2
        rw [show p.word.toNat = 2 ^ 31 + new.length by omega]
        exact .uncompressed lm b1
  | @«end» p q seen want got file out n c g _ ih =>
    intro l
    have ih := ih (by simp; omega)
    means n
    intro d f
    obtain ⟨rfl, h2, rfl⟩ := end_eq.1 g
    have hc : contentSum p = d.contentSum := by rw [← f.desc]; rfl
    refine ⟨[], seen, file, out, .nil _, ?_, ?_, rfl, ih.magic rfl⟩
    · intro n hn
      rw [← f.desc] at hn
      simp only [desc, descOf] at hn
      split at hn
      · next b3 =>
        cases hn
        by_cases z : p.Descriptor.ContentSize = 0
        · exact .inr (by rw [z]; rfl)
        · have := h2 ⟨fun h => by have := (size_bit _).1 h; omega, z⟩
          rw [f.size] at this; have := congrArg UInt64.toNat this
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact .inl this.symm
      · cases hn
    · rw [hc] at c ⊢
      simp only [Desc.outSum, List.nil_append]
      split
      · next h => simp only [h, ite_true] at c; rw [c]
      · rfl
/-- All that `Reader` reads without an error is a file, and what it returns is what that file can be read as. No output has 2^64 bytes. -/
theorem Reads.clear (h : Reads dict p [] file out) (n : p.next = 0) (l : out.length < 2 ^ 64) : Fmt.Clear dict file out := (h.means (by simpa using l)).magic n

/-! ### A file is accepted -/
theorem block_frame (h : p.legacy = false) : Goes (parser.block (some p) x) q ↔ if x = 0 then q = { p with next := 6 } else Goes (parser.data (some p) x) q :=
  block_eq.trans (iff_of_eq (ite_eq_right (by rw [h]; decide)))
theorem block_legacy (h : p.legacy = true) : Goes (parser.block (some p) x) q ↔
    if x = 407642370 then q = p else if x = (conv p.size : UInt32) then q = { p with next := 4 }
    else if x = 407708164 ∨ x >>> 4 = 25481893 then Goes (parser.magic (some p) x) q else Goes (parser.data (some p) x) q :=
  block_eq.trans (iff_of_eq (ite_eq_left h))
theorem xxh32_lt (l : List Byte) : Fmt.xxh32 l < 2 ^ 32 := BitVec.isLt _
/-- A block of a frame, or of a legacy one, whose size word has been read. -/
theorem read_data {data new : List Byte} {x : UInt32} {t : List Byte} (hx : x.toNat % 2 ^ 31 = data.length) (st : Stands dict seen { p with word := x, length := sizeOf x, next := 5 } data new)
    (r : Reads dict { p with word := x, length := sizeOf x, next := 3, size := p.size + .ofNat new.length } (seen ++ new) file out)
    (ht : t = if blockSums p then le 4 (Fmt.xxh32 data) else []) :
    Reads dict { p with word := x, length := sizeOf x, next := 5 } seen (data ++ (t ++ file)) (new ++ out) := by
  subst ht
  exact Reads.data (p := { p with word := x, length := sizeOf x, next := 5 }) (q := { p with word := x, length := sizeOf x, next := 3 }) rfl
    (by show _ = (sizeOf x).toInt; rw [size_of, hx]) st rfl r
theorem data_goes {x : UInt32} (h : x.toNat % 2 ^ 31 ≤ p.most.toInt) : Goes (parser.data (some p) x) { p with word := x, length := sizeOf x, next := 5 } :=
  data_eq.2 ⟨Int64.le_iff_toInt_le.2 (by rw [size_of]; exact h), rfl⟩
/-- The blocks of a frame, its end mark and its checksum. -/
theorem read_blocks {d : Desc} {enc fin : List Byte} (b : Blocks d dict seen enc fin) (sz : ∀ n ∈ d.size, n = fin.length ∨ n = 0) (r : ∀ q : parser, q.next = 0 → Reads dict q [] file out) :
    ∀ p : parser, p.next = 3 → InFrame p d seen → ∃ new, fin = seen ++ new ∧ Reads dict p seen (enc ++ (le 4 0 ++ (d.outSum fin ++ file))) (new ++ out) := by
  induction b with
  | nil seen =>
    intro p n f
    refine ⟨[], (List.append_nil _).symm, ?_⟩
    have hc : contentSum p = d.contentSum := by rw [← f.desc]; rfl
    have hz : sized { p with next := 6 } → p.size = p.Descriptor.ContentSize := by
      rintro ⟨h1, h2⟩
      have b3 : p.Descriptor.Flags.toNat / 8 % 2 = 1 := by have h1 := mt (size_bit _).2 h1; dsimp only at h1; omega
      have := sz p.Descriptor.ContentSize.toNat (by rw [← f.desc]; simp only [desc, descOf, b3, ite_true]; rfl)
      rcases this with h | h
      · rw [f.size, ← h]; exact UInt64.ofNat_toNat
      · exact absurd (UInt64.toNat_inj.1 h) h2
    refine .block (x := 0) (q := { p with next := 6 }) n ((block_frame f.legacy).2 (by simp)) ?_
    have g (w : UInt32) : Goes (parser.end (some { p with next := 6 }) w w) { p with next := 0 } := end_eq.2 ⟨rfl, hz, rfl⟩
    by_cases c : d.contentSum = true
    · have := Reads.end (dict := dict) (seen := seen) (file := file) (out := out) (want := .ofNat (Fmt.xxh32 seen)) rfl
        (by rw [show contentSum { p with next := 6 } = true from hc.trans c]; exact of_nat (xxh32_lt _)) (g _) (r _ rfl)
      rw [show contentSum { p with next := 6 } = true from hc.trans c, of_nat (xxh32_lt _)] at this
      simpa only [Desc.outSum, c, List.nil_append] using this
    · have c' : contentSum { p with next := 6 } = false := by rw [show contentSum { p with next := 6 } = _ from hc]; simpa using c
      have := Reads.end (dict := dict) (seen := seen) (file := file) (out := out) (want := 0) (got := 0) rfl (by rw [c']; exact ⟨rfl, rfl⟩) (g _) (r _ rfl)
      rw [c'] at this
      simpa only [Desc.outSum, c, List.nil_append, Bool.false_eq_true, ite_false] using this
  | @compressed seen data new enc fin b l l' _ ih =>
    intro p n f
    have M := d.max_lt f.ok
    have pos := b.pos
    have hx : (UInt32.ofNat data.length).toNat = data.length := of_nat (by omega)
    obtain ⟨new', e, r'⟩ := ih sz { p with word := .ofNat data.length, length := sizeOf (.ofNat data.length), next := 3, size := p.size + .ofNat new.length } rfl ⟨f.1, f.2, f.3, f.4, add_size f.size⟩
    refine ⟨new ++ new', by rw [e, List.append_assoc], ?_⟩
    have := Reads.block (dict := dict) (x := .ofNat data.length) n (q := { p with word := .ofNat data.length, length := sizeOf (.ofNat data.length), next := 5 })
      ((block_frame f.legacy).2 <| by
          rw [ite_eq_right (by rw [num, hx]; exact Nat.ne_of_gt pos)]; exact data_goes (by rw [hx, f.most]; omega))
      (read_data (data := data) (new := new) (by rw [hx]; omega) (stands_iff.2 ⟨by simp only [room, f.legacy, Bool.false_eq_true, ite_false]; rw [← f.desc] at l'; exact l', by
        have z : data ≠ [] := List.length_pos_iff.1 pos
        have c : (UInt32.ofNat data.length).toNat < 2 ^ 31 := by omega
        simp only [c, z, ne_eq, not_false_eq_true, and_self, ite_true, f.legacy, Bool.false_eq_true, ite_false]
        rw [← f.desc] at b; exact b⟩) r' (t := d.blockSum data) (by rw [← f.desc]; rfl))
    rw [hx] at this
    simpa only [List.append_assoc] using this
  | @uncompressed seen data enc fin l _ ih =>
    intro p n f
    have M := d.max_lt f.ok
    have hx : (UInt32.ofNat (2 ^ 31 + data.length)).toNat = 2 ^ 31 + data.length := of_nat (by omega)
    obtain ⟨new', e, r'⟩ := ih sz { p with word := .ofNat (2 ^ 31 + data.length), length := sizeOf (.ofNat (2 ^ 31 + data.length)), next := 3, size := p.size + .ofNat data.length } rfl
      ⟨f.1, f.2, f.3, f.4, add_size f.size⟩
    refine ⟨data ++ new', by rw [e, List.append_assoc], ?_⟩
    have := Reads.block (dict := dict) (x := .ofNat (2 ^ 31 + data.length)) n (q := { p with word := .ofNat (2 ^ 31 + data.length), length := sizeOf (.ofNat (2 ^ 31 + data.length)), next := 5 })
      ((block_frame f.legacy).2 <| by
          rw [ite_eq_right (by rw [num, hx]; show ¬ _ = 0; omega)]; exact data_goes (by rw [hx, f.most]; omega))
      (read_data (data := data) (new := data) (by rw [hx]; omega) (stands_iff.2 ⟨by simp only [room, f.legacy, Bool.false_eq_true, ite_false]; rw [← f.desc] at l; exact l, by
        have c : ¬ (UInt32.ofNat (2 ^ 31 + data.length)).toNat < 2 ^ 31 := by omega
        simp only [c, false_and, ite_false]⟩) r' (t := d.blockSum data) (by rw [← f.desc]; rfl))
    rw [hx] at this
    simpa only [List.append_assoc] using this
/-- Where the parser is for `Fmt.Frames`. -/
def At : Option Nat → parser → List Byte → Prop
  | none, p, _ => p.next = 0
  | some n, p, seen => p.next = 3 ∧ InLegacy p seen ∧ seen.length = n
/-- The magic number of a frame, or of a skippable one. -/
theorem read_magic {s : Option Nat} (a : At s p seen) (ap : Apart s x.toNat) {k : next} (h : x = 407708164 ∧ k = 2 ∨ x >>> 4 = 25481893 ∧ k = 1) :
    ∃ seen', Reads dict { p with next := k } seen' file out → Reads dict p seen (le 4 x.toNat ++ file) out := by
  have g : Goes (parser.magic (some p) x) { p with next := k } := by
    rw [magic_eq]; rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact .inl ⟨h, rfl⟩
    · exact .inr (.inr ⟨h, rfl⟩)
  match s, a with
  | none, a => exact ⟨[], .magic a g⟩
  | some n, ⟨a, il, e⟩ =>
    refine ⟨seen, .block a ?_⟩
    have h1 : x ≠ 407642370 := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> rintro rfl <;> revert h <;> decide
    have h2 : x ≠ (conv p.size : UInt32) := fun c => ap n rfl (by rw [c, low_size il.size, e])
    have h3 : x = 407708164 ∨ x >>> 4 = 25481893 := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [block_legacy il.legacy]; simp only [h1, h2, h3, ite_true, ite_false]; exact g
/-- The size word of a block with data in a legacy frame. It may also be the size of the output so far. -/
theorem read_word (n : p.next = 3) (il : InLegacy p seen) (h1 : 0 < x.toNat % 2 ^ 31) (h2 : x.toNat % 2 ^ 31 ≤ 8421520) (ne : file ≠ [])
    (r : Reads dict { p with word := x, length := sizeOf x, next := 5 } seen file out) : Reads dict p seen (le 4 x.toNat ++ file) out := by
  have g (k : next) : Goes (parser.data (some { p with next := k }) x) { p with word := x, length := sizeOf x, next := 5 } :=
    data_goes (p := { p with next := k }) (by show _ ≤ p.most.toInt; rw [il.most]; show _ ≤ (8421520 : Int); omega)
  have xl := UInt32.toNat_lt x
  have m1 : x ≠ 407642370 := by rw [Ne, num]; show ¬ _ = 407642370; omega
  have m2 : ¬ (x = 407708164 ∨ x >>> 4 = 25481893) := by
    rw [skip_iff, num]; show ¬ (_ = 407708164 ∨ _); rintro (h | ⟨k, _, h⟩) <;> omega
  by_cases c : x = (conv p.size : UInt32)
  · refine .block (q := { p with next := 4 }) n ((block_legacy il.legacy).2 (by simp only [m1, ← c, ite_true, ite_false])) (.peek rfl ne (peek_true.2 ⟨?_, ?_⟩) r)
    · show sizeOf (conv p.size) ≠ 0
      rw [← c]; intro h; have := size_of x; rw [h] at this; have e : (0 : Int64).toInt = 0 := rfl; omega
    · show Goes (parser.data _ (conv p.size)) _
      rw [← c]; exact g 4
  · refine .block n ?_ r
    rw [block_legacy il.legacy]; simp only [m1, m2, c, ite_false]
    exact g p.next
theorem reads_frames {s : Option Nat} (h : Frames True dict s file out) : ∀ (p : parser) (seen : List Byte), At s p seen → Reads dict p seen file out := by
  induction h with
  | @nil s =>
    intro p seen a
    match s, a with
    | none, a => exact .stop (by rw [mayEnd_eq, a]; simp) (by rw [a]; decide)
    | some n, ⟨a, il, _⟩ => exact .stop (by rw [mayEnd_eq, a, il.legacy]; simp) (by rw [a]; decide)
  | @frame s f new file out fr ap _ ih =>
    intro p seen a
    obtain ⟨d, enc, o, b, sz, rfl⟩ := fr
    obtain ⟨seen', m⟩ := read_magic (dict := dict) (x := 407708164) (k := 2) (file := d.fields ++ [Fmt.b (Fmt.xxh32 d.fields / 256)] ++ (enc ++ (le 4 0 ++ (d.outSum new ++ file)))) (out := new ++ out)
      a (ap trivial) (.inl ⟨rfl, rfl⟩)
    obtain ⟨b', f', n, w, w', q, h1, h2, h3, h4, h5, h6, h7⟩ := descriptor_takes o { p with next := 2 }
    obtain ⟨new', e, r⟩ := read_blocks b sz (fun q n => ih q [] n) q h6 h7
    rw [List.nil_append] at e; subst e
    have := m (h1 ▸ .descriptor rfl h2 h3 h4 h5 r)
    simp only [Desc.header, List.append_assoc] at this ⊢
    exact this
  | @skippable s k data file out k1 l ap _ ih =>
    intro p seen a
    have hx : (UInt32.ofNat (0x184D2A50 + k)).toNat = 0x184D2A50 + k := of_nat (by omega)
    obtain ⟨seen', m⟩ := read_magic (dict := dict) (x := .ofNat (0x184D2A50 + k)) (k := 1) (file := le 4 data.length ++ (data ++ file)) (out := out)
      a (by rw [hx]; exact ap trivial) (.inr ⟨(skip_iff _).2 ⟨k, k1, hx⟩, rfl⟩)
    rw [hx] at m
    exact m (.skip rfl l skipped_eq (ih _ _ rfl))
  | @legacy s file out _ ih =>
    intro p seen a
    match s, a with
    | none, a => exact .magic (x := 407642370) a (magic_eq.2 (.inr (.inl ⟨rfl, rfl⟩))) (ih _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    | some n, ⟨a, il, e⟩ => exact .block (x := 407642370) (q := p) a ((block_legacy il.legacy).2 (by simp)) (ih _ _ ⟨a, il, e⟩)
  | @compressed n data new file out b l l' _ ih =>
    rintro p seen ⟨a, il, rfl⟩
    have pos := b.pos
    have l : data.length ≤ 8421520 := l
    have hx : (UInt32.ofNat data.length).toNat = data.length := of_nat (by omega)
    have z : data ≠ [] := List.length_pos_iff.1 pos
    have := read_word (dict := dict) (x := .ofNat data.length) a il (by omega) (by omega) (by simp [z]) (read_data (data := data) (new := new) (t := []) (file := file) (out := out) (by rw [hx]; omega)
      (stands_iff.2 ⟨by simp only [room, il.legacy, ite_true]; exact l', by
        have c : (UInt32.ofNat data.length).toNat < 2 ^ 31 := by omega
        simp only [c, z, ne_eq, not_false_eq_true, and_self, ite_true, il.legacy]; exact b⟩)
      (ih _ _ ⟨rfl, ⟨il.1, il.2, il.3, add_size il.size⟩, List.length_append⟩) (by simp [blockSums, il.flags]))
    rw [hx] at this; exact this
  | @uncompressed n data file out pos l _ ih =>
    rintro p seen ⟨a, il, rfl⟩
    have l0 : data.length ≤ 8388608 := l
    have hx : (UInt32.ofNat (2 ^ 31 + data.length)).toNat = 2 ^ 31 + data.length := of_nat (by omega)
    have := read_word (dict := dict) (x := .ofNat (2 ^ 31 + data.length)) a il (by omega) (by omega) (by simp [List.length_pos_iff.1 pos]) (read_data (data := data) (t := []) (file := file) (out := out) (new := data) (by rw [hx]; omega)
      (stands_iff.2 ⟨by simp only [room, il.legacy, ite_true]; exact l, by
        have c : ¬ (UInt32.ofNat (2 ^ 31 + data.length)).toNat < 2 ^ 31 := by omega
        simp only [c, false_and, ite_false]⟩)
      (ih _ _ ⟨rfl, ⟨il.1, il.2, il.3, add_size il.size⟩, List.length_append⟩) (by simp [blockSums, il.flags]))
    rw [hx] at this; exact this
  | @empty n m file out hm ap _ ih =>
    rintro p seen ⟨a, il, rfl⟩
    have hx : (UInt32.ofNat m).toNat = m := of_nat (by omega)
    have m1 : UInt32.ofNat m ≠ 407642370 := by rw [Ne, num, hx]; show ¬ _ = 407642370; omega
    have m2 : ¬ (UInt32.ofNat m = 407708164 ∨ UInt32.ofNat m >>> 4 = 25481893) := by
      rw [skip_iff, num, hx]; show ¬ (_ = 407708164 ∨ _); rintro (h | ⟨k, _, h⟩) <;> omega
    have m3 : UInt32.ofNat m ≠ (conv p.size : UInt32) := by rw [Ne, num, hx, low_size il.size]; exact fun h => ap h.symm
    have e0 : p.size + .ofNat ([] : List Byte).length = p.size := by simp
    have := Reads.block (dict := dict) (x := .ofNat m) (q := { p with word := .ofNat m, length := sizeOf (.ofNat m), next := 5 }) a
      ((block_legacy il.legacy).2 <| by
          simp only [m1, m2, m3, ite_false]
          refine data_goes ?_; rw [hx, il.most]; show _ ≤ (8421520 : Int); omega)
      (read_data (t := []) (file := file) (out := out) (data := []) (new := []) (by rw [hx]; simp; omega) (stands_iff.2 ⟨by simp, by simp⟩)
        (ih _ _ ⟨rfl, ⟨il.1, il.2, il.3, by show p.size + _ = _; rw [e0, List.append_nil]; exact il.size⟩, by rw [List.append_nil]⟩) (by simp [blockSums, il.flags]))
    rw [hx] at this; exact this
  | @size n =>
    rintro p seen ⟨a, il, rfl⟩
    rw [← le_low il.size, ← List.append_nil (le 4 _)]
    by_cases m1 : (conv p.size : UInt32) = 407642370
    · exact .block (q := p) a ((block_legacy il.legacy).2 (by simp [m1])) (.stop (by rw [mayEnd_eq, a, il.legacy]; simp) (by rw [a]; decide))
    · exact .block (q := { p with next := 4 }) a ((block_legacy il.legacy).2 (by simp only [m1, ite_true, ite_false])) (.image rfl (peek_false.2 rfl) (.stop (by rw [mayEnd_eq]; simp) (by show (0 : UInt8) ≠ 4; decide)))
/-- `Reader` reads all of a file, and returns what it can be read as. -/
theorem Reads.of_clear (h : Fmt.Clear dict file out) (n : p.next = 0) : Reads dict p [] file out := reads_frames h p [] n
end internal.lz4stream
