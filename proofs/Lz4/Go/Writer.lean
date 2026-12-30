import Lz4.TCB.Writer
import Lz4.Go.DictBoth
import Lz4.Go.Header
import Lz4.Go.Reader
/-! # What `Writer` writes is a frame that can be read as its input

`Writes` of `Lz4/TCB/Writer.lean` is what the code that does the I/O does. -/
open Go2Lean Std.WP
open Fmt (le le_length Desc Frames Blocks Reading)
open Bridge (bytes bytes_len)
open Lz4.Block (Byte)

namespace Fmt
/-- A match goes back 65535 bytes at most, so what a dictionary has before those does not matter. -/
theorem Seqs.cut {a dict out enc fin : List Byte} (l : 65535 ≤ dict.length) (h : Seqs (a ++ dict) out enc fin) : Seqs dict out enc fin := by
  induction h with
  | nil => exact .nil _
  | @cons out lits m rest fin off h4 h1 h6 _ hm _ ih =>
    refine .cons h4 h1 h6 (by omega) (fun i hi => ?_) ih
    have := hm i hi
    simp only [List.append_assoc, List.length_append] at this ⊢
    rw [List.getElem?_append_right (l₁ := a) (by omega), List.getElem?_append_right (l₁ := a) (by omega)] at this
    rw [show dict.length + (out.length + lits.length) + i = a.length + dict.length + (out.length + lits.length) + i - a.length by omega, this]
    congr 1; omega
theorem Reading.cut {a dict data out : List Byte} (l : 65535 ≤ dict.length) (h : Reading (a ++ dict) data out) : Reading dict data out :=
  h.imp (fun ⟨e, p, i, w, h1, h2, h3⟩ => ⟨e, p, i, w, h1, h2.cut l, h3⟩) fun ⟨h1, h2⟩ => ⟨h1, h2.cut l⟩
end Fmt

namespace internal.lz4stream
open internal.lz4block (Compressor CompressorHC DictCompressor ready readyHC readyBoth blockWith len64 le64)
set_option maxHeartbeats 1600000
/-- What a call returned is what its contract says. -/
theorem after {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop} (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄) (p : P) {w w' : World} {r : α} (e : x w = .ok (r, w')) : Q r := by
  obtain ⟨r', e', q⟩ := GoIO.ok_of_triple h p w
  have e' : (fun p => p.1) <$> x w = .ok r' := e'
  rw [e] at e'; cases e'; exact q

/-! ### A block -/
theorem Compresses.block {dict src dst dst' : Slice UInt8} {n : Int64} (C : Compresses dict src dst n dst') (h1 : src.data.size ≤ 8388608) (h2 : dst.data.size ≤ 16777216) :
    dst'.data.size = dst.data.size ∧ 0 ≤ n.toInt ∧ (0 < n.toInt → blockWith dst' src dict n) ∧ (n.toInt ≤ 0 → dst.data.size < Lz4.Enc.bound src.data.size) := by
  have z0 (z : dict.data.size = 0) : dict.len = 0 := Int64.toInt_inj.1 (by rw [len64, z]; rfl)
  have zero (x : Int64) (h : x.toInt ≤ 0) (h' : 0 ≤ x.toInt) : x.toInt = 0 := by omega
  cases C with
  | @fast c err c' src' w w' z r e =>
    obtain ⟨⟨⟨⟨a1, a2⟩, _⟩, _⟩, ⟨a3, a4⟩, a5, a6⟩ := after (Compressor.CompressBlock.correct c src dst) ⟨by simp only [Slice.size]; omega, r⟩ e
    obtain rfl : src' = src := a2
    have a1 : dst'.data.size = dst.data.size := Int.ofNat.inj a1
    refine ⟨a1, a3, fun h => internal.lz4block.with_none (z0 z) (a5 ⟨Classical.byContradiction fun c => ?_, h⟩), fun h => ?_⟩
    · have := a4 c; omega
    · have : dst'.data.size < _ := a6 (.inr h); rwa [a1] at this
  | @hc c level err c' w w' z r e =>
    obtain ⟨⟨⟨⟨a1, _⟩, _⟩, _⟩, ⟨a3, a4⟩, a5, a6, a7⟩ := after (CompressorHC.CompressBlock.correct c src dst level) ⟨⟨r, by simp only [Slice.size]; omega⟩, by simp only [Slice.size]; omega⟩ e
    have a1 : dst'.data.size = dst.data.size := Int.ofNat.inj a1
    refine ⟨a1, a3, fun h => internal.lz4block.with_none (z0 z) (a5 ⟨Classical.byContradiction fun c => ?_, h⟩), fun h => ?_⟩
    · have := a4 c; omega
    · have : internal.lz4block.short dst' src := by
        by_cases c : err = none
        · exact a6 ⟨c, h⟩
        · exact (a7 c).resolve_right (by simp only [Slice.size]; omega)
      have : dst'.data.size < _ := this; rwa [a1] at this
  | @dict c level err c' src' w w' r e =>
    obtain ⟨⟨⟨⟨a1, a2⟩, _⟩, _⟩, ⟨a3, a4⟩, a5, a6, a7⟩ := after (DictCompressor.CompressBlock.correct c src dst dict level) ⟨by simp only [Slice.size]; omega, r⟩ e
    obtain rfl : src' = src := a2
    have a1 : dst'.data.size = dst.data.size := Int.ofNat.inj a1
    refine ⟨a1, a3, fun h => a5 ⟨Classical.byContradiction fun c => ?_, h⟩, fun h => ?_⟩
    · have := a4 c; omega
    · have : internal.lz4block.short dst' src' := by
        by_cases c : err = none
        · exact a6 ⟨c, h⟩
        · exact (a7 c).resolve_right (by simp only [Slice.size]; omega)
      have : dst'.data.size < _ := this; rwa [a1] at this

/-! ### Setters -/
macro "setter " h:ident : tactic => `(tactic| simp [DescriptorFlags.VersionSet, DescriptorFlags.BlockIndependenceSet, DescriptorFlags.DictIDSet, DescriptorFlags.ContentChecksumSet,
  DescriptorFlags.SizeSet, DescriptorFlags.BlockChecksumSet, DescriptorFlags.BlockSizeIndexSet, DataBlockSize.UncompressedSet, DataBlockSize.sizeSet',
  Ptr.get, Ptr.modify, bind, Except.bind, pure, Except.pure] at $h:ident)
theorem or_and16 (a b c : UInt16) : (a ||| b) &&& c = a &&& c ||| b &&& c := by
  apply UInt16.toBitVec_inj.1; ext i; simp [Bool.and_or_distrib_right]
theorem or_and32 (a b c : UInt32) : (a ||| b) &&& c = a &&& c ||| b &&& c := by
  apply UInt32.toBitVec_inj.1; ext i; simp [Bool.and_or_distrib_right]
theorem keeps' {f m : UInt16} (h : f &&& 36610 = 0) : (f &&& m) &&& 36610 = 0 := by
  rw [UInt16.and_assoc, UInt16.and_comm m, ← UInt16.and_assoc, h, UInt16.zero_and]
theorem keeps {f m v : UInt16} (h : f &&& 36610 = 0) (hv : v &&& 36610 = 0) : (f &&& m ||| v) &&& 36610 = 0 := by
  rw [or_and16, hv, keeps' h, UInt16.or_zero]
theorem Inits.flags {fd fd' : FrameDescriptor} (h : Inits fd fd') : fd' = { fd with flags := ((fd.flags &&& 65343 ||| 64) &&& 65503) ||| 32 } := by
  unfold Inits FrameDescriptor.initW at h
  setter h
  exact h.symm
theorem FrameDescriptor.SetSize.sets (fd : FrameDescriptor) (n : UInt64) :
    FrameDescriptor.SetSize (some fd) n = .ok (some { fd with contentSize := n, flags := fd.flags &&& ~~~8 ||| if n = 0 then 0 else 8 }) := by
  unfold FrameDescriptor.SetSize
  by_cases h : n = 0
  · subst h; simp only [ite_true, UInt16.or_zero]; rfl
  · have h' : decide (n > 0) = true := decide_eq_true (UInt64.pos_iff_ne_zero.2 h)
    rw [h', ite_eq_right h]; rfl
theorem FrameDescriptor.SetDictID.sets (fd : FrameDescriptor) (id : UInt32) :
    FrameDescriptor.SetDictID (some fd) id = .ok (some { fd with dictID := id, flags := fd.flags &&& ~~~1 ||| if id = 0 then 0 else 1 }) := by
  unfold FrameDescriptor.SetDictID
  by_cases h : id = 0
  · subst h; simp only [ite_true, UInt16.or_zero]; rfl
  · rw [decide_eq_true h, ite_eq_right h]; rfl
theorem FrameDescriptor.SetBlockChecksum.sets (fd : FrameDescriptor) (v : Bool) :
    FrameDescriptor.SetBlockChecksum (some fd) v = .ok (some { fd with flags := fd.flags &&& ~~~16 ||| if v then 16 else 0 }) := by
  cases v
  · simp only [Bool.false_eq_true, ite_false, UInt16.or_zero]; rfl
  · rfl
theorem FrameDescriptor.SetContentChecksum.sets (fd : FrameDescriptor) (v : Bool) :
    FrameDescriptor.SetContentChecksum (some fd) v = .ok (some { fd with flags := fd.flags &&& ~~~4 ||| if v then 4 else 0 }) := by
  cases v
  · simp only [Bool.false_eq_true, ite_false, UInt16.or_zero]; rfl
  · rfl
theorem FrameDescriptor.SetBlockSize.sets (fd : FrameDescriptor) (size : UInt32) (legacy : Bool) (i : UInt16)
    (h : (size, i) ∈ [(65536, 4), (262144, 5), (1048576, 6), (4194304, 7)] ∨ legacy = true ∧ size = 8388608 ∧ i = 3) :
    FrameDescriptor.SetBlockSize (some fd) size legacy = .ok (none, some { fd with flags := fd.flags &&& ~~~(0x7000 : UInt16) ||| i <<< 12 }) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩
  all_goals first | rfl | (cases legacy <;> rfl)
theorem FrameDescriptor.SetBlockSize.rejects (fd : FrameDescriptor) (size : UInt32) (legacy : Bool) (h : size ∉ [65536, 262144, 1048576, 4194304])
    (l : ¬(legacy = true ∧ size = 8388608)) : ∃ e, FrameDescriptor.SetBlockSize (some fd) size legacy = .ok (some e, some fd) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold FrameDescriptor.SetBlockSize internal.lz4block.IsValid internal.lz4block.Index
  simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  by_cases c : size = 8388608
  · subst c; cases legacy
    · exact ⟨_, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ l
  · simp only [ite_eq_right c]; cases legacy <;> exact ⟨_, rfl⟩
/-- No option sets a reserved bit. -/
theorem Configured.reserved {fd : FrameDescriptor} (h : Configured fd) : fd.flags &&& 36610 = 0 := by
  induction h with
  | new => rfl
  | @blockSize fd fd' size legacy _ e ih =>
    by_cases k : size ∈ [65536, 262144, 1048576, 4194304] ∨ legacy = true ∧ size = 8388608
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at k
      rcases k with (rfl | rfl | rfl | rfl) | ⟨rfl, rfl⟩
      · rw [FrameDescriptor.SetBlockSize.sets fd _ _ 4 (by simp)] at e; cases e; exact keeps ih (by decide)
      · rw [FrameDescriptor.SetBlockSize.sets fd _ _ 5 (by simp)] at e; cases e; exact keeps ih (by decide)
      · rw [FrameDescriptor.SetBlockSize.sets fd _ _ 6 (by simp)] at e; cases e; exact keeps ih (by decide)
      · rw [FrameDescriptor.SetBlockSize.sets fd _ _ 7 (by simp)] at e; cases e; exact keeps ih (by decide)
      · rw [FrameDescriptor.SetBlockSize.sets fd _ _ 3 (by simp)] at e; cases e; exact keeps ih (by decide)
    · obtain ⟨_, r⟩ := FrameDescriptor.SetBlockSize.rejects fd size legacy (fun m => k (.inl m)) (fun m => k (.inr m))
      rw [r] at e; cases e
  | size _ e ih => rw [FrameDescriptor.SetSize.sets] at e; cases e; exact keeps ih (by split <;> rfl)
  | dictID _ e ih => rw [FrameDescriptor.SetDictID.sets] at e; cases e; exact keeps ih (by split <;> rfl)
  | blockSums _ e ih => rw [FrameDescriptor.SetBlockChecksum.sets] at e; cases e; exact keeps ih (by split <;> rfl)
  | contentSum _ e ih => rw [FrameDescriptor.SetContentChecksum.sets] at e; cases e; exact keeps ih (by split <;> rfl)
  | init _ e ih => rw [e.flags]; exact keeps (keeps ih rfl) rfl
  | checksum _ ih => exact ih
/-- The flags of a frame are those of a descriptor by the format, and its blocks are independent. -/
theorem Inits.fits {fd fd' : FrameDescriptor} {i : internal.lz4block.BlockSizeIndex} (c : Configured fd) (h : Inits fd fd') (hi : DescriptorFlags.BlockSizeIndex fd'.flags = .ok i)
    (v : internal.lz4block.BlockSizeIndex.IsValid i = .ok true) : Fits fd'.flags.toNat ∧ fd'.flags.toNat / 32 % 2 = 1 ∧ (i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) ∧ i.toNat = fd'.flags.toNat / 4096 % 8 := by
  have R := (reserved_bits _).1 (Configured.init c h).reserved
  have F := congrArg FrameDescriptor.flags h.flags
  dsimp only at F
  have t (k : Nat) : fd'.flags.toNat.testBit k = ((fd.flags.toNat.testBit k && Nat.testBit 65343 k || Nat.testBit 64 k) && Nat.testBit 65503 k || Nat.testBit 32 k) := by
    rw [F, UInt16.toNat_or, UInt16.toNat_and, UInt16.toNat_or, UInt16.toNat_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_or, Nat.testBit_and]; rfl
  have t5 := t 5; have t6 := t 6; have t7 := t 7
  simp only [show Nat.testBit 65343 5 = true by decide, show Nat.testBit 65343 6 = false by decide, show Nat.testBit 65343 7 = false by decide, show Nat.testBit 64 5 = false by decide,
    show Nat.testBit 64 6 = true by decide, show Nat.testBit 64 7 = false by decide, show Nat.testBit 65503 5 = false by decide, show Nat.testBit 65503 6 = true by decide,
    show Nat.testBit 65503 7 = true by decide, show Nat.testBit 32 5 = true by decide, show Nat.testBit 32 6 = false by decide, show Nat.testBit 32 7 = false by decide,
    Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not, Nat.reducePow] at t5 t6 t7
  have v : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    unfold internal.lz4block.BlockSizeIndex.IsValid at v
    split at v
    · assumption
    · cases v
  have hi : (conv ((fd'.flags >>> 12) &&& 7) : UInt8) = i := Except.ok.inj hi
  have C := code_bits fd'.flags
  rw [hi] at C
  have := (valid_iff i).1 v
  exact ⟨⟨by omega, R.1, R.2.1, R.2.2, by omega⟩, t5, v, C⟩

/-! ### A size word -/
theorem conv_len {n : Nat} (h : n < 2 ^ 31) : ((conv (Int64.ofNat n) : UInt32) &&& 2147483647).toNat = n := by
  have e : (conv (Int64.ofNat n) : UInt32).toNat = n := by
    show (UInt32.ofInt (Int64.ofNat n).toInt).toNat = n
    rw [Int64.toInt_ofNat_of_lt (by omega)]; simp [UInt32.ofInt]; omega
  rw [UInt32.toNat_and, e]
  exact (Nat.and_two_pow_sub_one_eq_mod n 31).trans (Nat.mod_eq_of_lt h)
theorem word_data {w w' w'' : UInt32} {r r' : Option DataBlockSize} {n : Nat} (h : n < 2 ^ 31) (e : DataBlockSize.UncompressedSet (some w) false = .ok (r, some w'))
    (e' : DataBlockSize.sizeSet' (some w') (.ofNat n) = .ok (r', some w'')) : w''.toNat = n := by
  setter e; setter e'
  rw [← e'.2, ← e.2, UInt32.and_assoc, show (2147483647 : UInt32) &&& 2147483648 = 0 from rfl, UInt32.and_zero, UInt32.zero_or, conv_len h]
theorem word_stored {w w' w'' : UInt32} {r r' : Option DataBlockSize} {n : Nat} (h : n < 2 ^ 31) (e : DataBlockSize.UncompressedSet (some w) true = .ok (r, some w'))
    (e' : DataBlockSize.sizeSet' (some w') (.ofNat n) = .ok (r', some w'')) : w''.toNat = 2 ^ 31 + n := by
  setter e; setter e'
  rw [← e'.2, ← e.2, or_and32, UInt32.and_assoc, show (2147483647 : UInt32) &&& 2147483648 = 0 from rfl, UInt32.and_zero, UInt32.zero_or, show (2147483648 : UInt32) &&& 2147483648 = 2147483648 from rfl,
    UInt32.toNat_or, conv_len h]
  exact (Nat.two_pow_add_eq_or_of_lt h 1).symm
/-- What a block is in the file. -/
theorem WritesBlock.shape {legacy : Bool} {fd : FrameDescriptor} {dict src : Slice UInt8} {enc : List Byte} (h : WritesBlock legacy fd dict src enc) (l : src.data.size ≤ 8388608) :
    ∃ data sum, DescriptorFlags.BlockChecksum fd.flags = .ok sum ∧ data.length ≤ (if legacy then Lz4.Enc.bound src.data.size else src.data.size) ∧
      (Reading (bytes dict) data (bytes src) ∧ enc = le 4 data.length ++ (data ++ if !legacy && sum then le 4 (Fmt.xxh32 data) else []) ∨
        legacy = false ∧ data = bytes src ∧ enc = le 4 (2 ^ 31 + data.length) ++ (data ++ if !legacy && sum then le 4 (Fmt.xxh32 data) else [])) := by
  obtain ⟨dst, dst', n, w, w', w'', r, r', data, sum, z, C, hd, e1, e2, hs, he⟩ := h
  have B : Lz4.Enc.bound src.data.size ≤ 8421520 := by simp only [Lz4.Enc.bound]; omega
  have b0 : src.data.size < Lz4.Enc.bound src.data.size := by simp only [Lz4.Enc.bound]; omega
  have zl : dst.data.size ≤ 8421520 := by rw [z]; split <;> omega
  obtain ⟨c1, c2, c3, c4⟩ := C.block l (by omega)
  refine ⟨data, sum, hs, ?_⟩
  by_cases h0 : n = 0
  · have n0 : n.toInt = 0 := by rw [h0]; rfl
    have hl : legacy = false := by
      cases legacy with
      | false => rfl
      | true => have := c4 (by omega); simp only [ite_true] at z; omega
    subst hl
    simp only [h0, ite_true, decide_true] at hd e1
    have L : data.length = src.data.size := by rw [hd, bytes_len]
    refine ⟨by simp [L], .inr ⟨rfl, hd, ?_⟩⟩
    rw [he, word_stored (by omega) e1 e2]
  · have n0 : 0 < n.toInt := by
      have : n.toInt ≠ 0 := fun c => h0 (Int64.toInt_inj.1 c)
      omega
    simp only [h0, ite_false, decide_false] at hd e1
    obtain ⟨V, n1⟩ := c3 n0
    have L : data.length = n.toInt.toNat := by rw [hd, List.length_take, bytes_len]; omega
    refine ⟨by rw [← z]; omega, .inl ⟨?_, ?_⟩⟩
    · rw [hd]; exact ((Fmt.decode_iff _ _ _ _).1 (V.decode (Nat.le_refl _))).2
    · rw [he, word_data (by omega) e1 e2]

/-! ### A file -/
section
variable {dict : Slice UInt8} {D src enc file : List Byte} {fd : FrameDescriptor} {most : Int64}
theorem most_len {s : Slice UInt8} (h : s.len ≤ most) : (s.data.size : Int) ≤ most.toInt := by rw [← len64]; exact le64.1 h
theorem WritesBlocks.frame {d : Desc} (cut : ∀ data new, Reading (bytes dict) data new → Reading D data new) (h : WritesBlocks false fd dict most src enc) (m : most.toInt = d.max)
    (hm : d.max ≤ 8388608) (hl : d.linked = false) (hs : DescriptorFlags.BlockChecksum fd.flags = .ok d.blockSums) : ∀ out, Blocks d D out enc (out ++ src) := by
  induction h with
  | nil => intro out; rw [List.append_nil]; exact .nil _
  | @cons s e rest encs l b _ ih =>
    intro out
    have l := most_len l
    obtain ⟨data, sum, h1, h2, h3⟩ := b.shape (by omega)
    obtain rfl : sum = d.blockSums := Except.ok.inj (h1.symm.trans hs)
    have h2 : data.length ≤ s.data.size := h2
    have T : (if !false && d.blockSums then le 4 (Fmt.xxh32 data) else []) = d.blockSum data := by simp [Desc.blockSum]
    rw [T] at h3
    have ih := ih (out ++ bytes s)
    rw [List.append_assoc] at ih
    rcases h3 with ⟨h3, rfl⟩ | ⟨_, h3, rfl⟩
    · rw [List.append_assoc, List.append_assoc]
      exact .compressed (by simp only [Desc.window, hl]; exact cut _ _ h3) (by omega) (by rw [bytes_len]; omega) ih
    · rw [List.append_assoc, List.append_assoc]
      subst h3; exact .uncompressed (by omega) ih
theorem WritesBlocks.legacy (cut : ∀ data new, Reading (bytes dict) data new → Reading [] data new) (h : WritesBlocks true fd dict most src enc) (m : most.toInt = 8388608) :
    ∀ k, Frames True D (some k) enc src := by
  induction h with
  | nil => intro k; exact .nil
  | @cons s e rest encs l b _ ih =>
    intro k
    have l := most_len l
    obtain ⟨data, sum, _, h2, h3⟩ := b.shape (by omega)
    have h2 : data.length ≤ Lz4.Enc.bound s.data.size := h2
    rcases h3 with ⟨h3, rfl⟩ | ⟨h, _⟩
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil, List.append_assoc]
      refine .compressed (cut _ _ h3) ?_ (by rw [bytes_len]; show _ ≤ 8388608; omega) (ih _)
      show _ ≤ Lz4.Enc.bound 8388608
      simp only [Lz4.Enc.bound] at h2 ⊢; omega
    · cases h
theorem size_eq {i : internal.lz4block.BlockSizeIndex} {f : Nat} (h : internal.lz4block.BlockSizeIndex.Size i = .ok most) (v : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) (e : i.toNat = f / 4096 % 8) :
    most.toInt = (descOf f 0 0).max := by
  rw [← most_eq v e]
  unfold internal.lz4block.BlockSizeIndex.Size at h
  rw [ite_eq_right (fun c => not_three c v)] at h
  exact congrArg _ (Except.ok.inj h).symm
theorem Writes.frames {legacy : Bool} (h : Writes legacy dict src file) (l : src.length < 2 ^ 64) (cut : ∀ data new, Reading (bytes dict) data new → Reading D data new) :
    Fmt.Clear D file src := by
  obtain ⟨fd, fd', b, b', n, w, w', i, most, enc, size, sum, hc, hm, hb, hh, hw, hz, hzl, hs, rfl⟩ := h
  cases legacy with
  | true =>
    obtain ⟨_, hd, hi⟩ := hc
    cases show Except.ok 3 = Except.ok i from hi
    obtain ⟨b'', w'', e, _, H⟩ := FrameDescriptor.header.legacy fd b w (by omega)
    cases e.symm.trans hh
    have D0 : bytes dict = [] := List.eq_nil_of_length_eq_zero (by rw [bytes_len, hd])
    have M : most.toInt = 8388608 := by rw [← Except.ok.inj hm]; rfl
    have F := hw.legacy (D := D) (fun _ _ r => by rwa [D0] at r) M 0
    show Frames _ _ _ ((bytes b').take 4 ++ _) _
    simp only [ite_true, List.append_nil]
    rw [H]; exact .legacy F
  | false =>
    obtain ⟨⟨fd0, c0, hi⟩, hx, hv⟩ := hc
    obtain ⟨fit, ind, v, vi⟩ := Inits.fits c0 hi hx hv
    have LF := UInt16.toNat_lt fd.flags
    obtain ⟨n', c, b'', w'', e, hn, _, H⟩ := FrameDescriptor.header.correct fd (descOf fd.flags.toNat fd.contentSize.toNat fd.dictID.toNat) b w (fits_le fit).symm
      (by intro n; simp only [descOf]; split <;> simp; exact fun h => h.symm) (by intro n; simp only [descOf]; split <;> simp; exact fun h => h.symm) (by omega)
    cases e.symm.trans hh
    have M := size_eq hm v vi
    generalize hD : descOf fd.flags.toNat fd.contentSize.toNat fd.dictID.toNat = d at *
    have dmax : d.max = (descOf fd.flags.toNat 0 0).max := by rw [← hD]; rfl
    have dl : d.linked = false := by rw [← hD]; simp [descOf, ind]
    have code : d.maxCode ≤ 7 := by rw [← hD]; simp only [descOf]; omega
    have flag (k : Nat) (hk : k < 16) : decide (fd.flags >>> UInt16.ofNat k &&& 1 ≠ 0) = (fd.flags.toNat / 2 ^ k % 2 == 1) := by
      have := bit fd.flags k hk
      by_cases c : fd.flags >>> UInt16.ofNat k &&& 1 = 0
      · have := this.1 c; simp [c, this]
      · have : fd.flags.toNat / 2 ^ k % 2 = 1 := by have := mt this.2 c; omega
        simp [c, this]
    have F := hw.frame (D := D) (d := d) cut (by rw [dmax]; exact M)
      (by rw [show (8388608 : Nat) = 2 ^ 23 from rfl]; exact Nat.pow_le_pow_right (by decide) (by omega)) dl
      (by rw [← hD]; exact congrArg _ (flag 4 (by decide))) []
    have S : sum = d.contentSum := by rw [← hD]; exact (Except.ok.inj hs).symm.trans (flag 2 (by decide))
    have Z : size = (fd.flags.toNat / 8 % 2 == 1) := (Except.ok.inj hz).symm.trans (flag 3 (by decide))
    have okd : d.Ok := by
      rw [← hD]
      refine ⟨?_, ?_, fit.code, by simp only [descOf]; omega⟩
      · intro n; simp only [descOf]; split <;> simp; rintro rfl; exact UInt64.toNat_lt _
      · intro n; simp only [descOf]; split <;> simp; rintro rfl; exact UInt32.toNat_lt _
    have G : Fmt.Frame D (d.header ++ (enc ++ (le 4 0 ++ d.outSum src))) src := by
      refine ⟨d, enc, okd, F, ?_, rfl⟩
      rw [← hD]; intro n; simp only [descOf]
      split
      · rename_i h8
        rintro ⟨⟩
        left
        have := hzl (by rw [Z, h8]; rfl)
        have := congrArg UInt64.toNat this
        rw [UInt64.toNat_ofNat_of_lt' l] at this
        exact this.symm
      · simp
    show Frames _ _ _ ((bytes b').take n.toInt.toNat ++ _) _
    simp only [ite_false, Bool.false_eq_true]
    have none_apart (m : Nat) : Fmt.Apart none m := fun _ h => by cases h
    have K := Frames.frame (strict := True) (s := none) G (fun _ => none_apart _) .nil
    rw [List.append_nil, List.append_nil] at K
    rw [hn, Int.toNat_natCast, H, S]; exact K
end
/-- What `Writer` writes is a file that can be read as its input. -/
theorem Writes.clear {legacy : Bool} {dict : Slice UInt8} {src file : List Byte} (h : Writes legacy dict src file) (l : src.length < 2 ^ 64) : Fmt.Clear (bytes dict) file src :=
  h.frames l fun _ _ => id
/-- `Reader` keeps the last 64 KiB of a dictionary. With those it reads the input back, and nothing else. -/
theorem Writes.reads {legacy : Bool} {dict : Slice UInt8} {src file out : List Byte} {p : parser} (h : Writes legacy dict src file) (l : src.length < 2 ^ 64) (n : p.next = 0)
    (lo : out.length < 2 ^ 64) : Reads ((bytes dict).drop (dict.data.size - 65536)) p [] file out ↔ out = src := by
  have C := h.frames (D := (bytes dict).drop (dict.data.size - 65536)) l fun data new r => by
    by_cases c : dict.data.size ≤ 65536
    · rwa [Nat.sub_eq_zero_of_le c]
    · rw [← List.take_append_drop (dict.data.size - 65536) (bytes dict)] at r
      exact r.cut (by rw [List.length_drop, bytes_len]; omega)
  exact ⟨fun r => (r.clear n lo).file.unique C.file, fun e => e ▸ Reads.of_clear C n⟩

/-! ### There is a file for every input
So `Writes` does not ask for what no `Writer` does. -/
theorem runs {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop} (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄) (p : P) (w : World) : ∃ r w', x w = .ok (r, w') := by
  obtain ⟨r, e, _⟩ := GoIO.ok_of_triple h p w
  have e : (fun p => p.1) <$> x w = .ok r := e
  cases c : x w with
  | error _ => rw [c] at e; cases e
  | ok v => exact ⟨_, _, rfl⟩
theorem slice_of (l : List Byte) (h : l.length < 2 ^ 63) : ∃ s : Slice UInt8, bytes s = l :=
  ⟨Slice.ofList (l.map UInt8.ofBitVec) (by rwa [List.length_map]), by rw [bytes, Slice.ofList_data_toList, List.map_map]; exact List.map_id _⟩
theorem WritesBlock.total (legacy : Bool) (fd : FrameDescriptor) (dict src : Slice UInt8) (l : src.data.size ≤ 8388608) : ∃ enc, WritesBlock legacy fd dict src enc := by
  have B : Lz4.Enc.bound src.data.size ≤ 8421520 := by simp only [Lz4.Enc.bound]; omega
  have R : (if legacy then Lz4.Enc.bound src.data.size else src.data.size) ≤ 8421520 := by split <;> omega
  obtain ⟨dst, hd⟩ := slice_of (List.replicate (if legacy then Lz4.Enc.bound src.data.size else src.data.size) 0) (by rw [List.length_replicate]; omega)
  have z := congrArg List.length hd
  rw [bytes_len, List.length_replicate] at z
  obtain ⟨⟨n, err, c', src', dst'⟩, w', e⟩ := runs (DictCompressor.CompressBlock.correct (some {}) src dst dict 0) ⟨by simp only [Slice.size]; omega, DictCompressor.zero⟩ default
  have u (v : Bool) : ∃ r x, DataBlockSize.UncompressedSet (some 0) v = .ok (r, some x) := by cases v <;> exact ⟨_, _, rfl⟩
  obtain ⟨r, x, hx⟩ := u (decide (n = 0))
  exact ⟨_, dst, dst', n, 0, x, _, r, _, _, _, z, .dict DictCompressor.zero e, rfl, hx, rfl, rfl, rfl⟩
theorem WritesBlocks.total (legacy : Bool) (fd : FrameDescriptor) (dict : Slice UInt8) (most : Int64) (m0 : 0 < most.toInt) (m1 : most.toInt ≤ 8388608) :
    ∀ (k : Nat) (src : List Byte), src.length ≤ k → ∃ enc, WritesBlocks legacy fd dict most src enc
  | 0, src, h => by obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); exact ⟨_, .nil⟩
  | k + 1, src, h => by
    by_cases c : src = []
    · subst c; exact ⟨_, .nil⟩
    have c := List.length_pos_iff.2 c
    obtain ⟨s, hs⟩ := slice_of (src.take most.toInt.toNat) (by rw [List.length_take]; omega)
    have z := congrArg List.length hs
    rw [bytes_len, List.length_take] at z
    obtain ⟨e, he⟩ := WritesBlock.total legacy fd dict s (by omega)
    obtain ⟨es, hes⟩ := WritesBlocks.total legacy fd dict most m0 m1 k (src.drop most.toInt.toNat) (by rw [List.length_drop]; omega)
    have := WritesBlocks.cons (le64.2 (by rw [len64]; omega)) he hes
    rw [hs, List.take_append_drop] at this
    exact ⟨_, this⟩
theorem Writes.total (legacy : Bool) (dict : Slice UInt8) (src : List Byte) (h : legacy = true → dict.data.size = 0) : ∃ file, Writes legacy dict src file := by
  obtain ⟨b, hb⟩ := slice_of (List.replicate 19 0) (by decide)
  have z := congrArg List.length hb
  rw [bytes_len, List.length_replicate] at z
  cases legacy with
  | true =>
    obtain ⟨b', w', e, _⟩ := FrameDescriptor.header.legacy {} b default (by omega)
    obtain ⟨enc, he⟩ := WritesBlocks.total true {} dict 8388608 (by decide) (by decide) src.length src (Nat.le_refl _)
    exact ⟨_, _, _, b, b', _, _, w', 3, _, enc, _, _, ⟨.new, h rfl, rfl⟩, rfl, z, e, he, rfl, nofun, rfl, rfl⟩
  | false =>
    have c0 : Configured { ({} : FrameDescriptor) with flags := 16384 } := .blockSize (size := 65536) (legacy := true) .new rfl
    have hi : Inits { ({} : FrameDescriptor) with flags := 16384 } { ({} : FrameDescriptor) with flags := 16480 } := rfl
    obtain ⟨fit, _⟩ := Inits.fits c0 hi rfl rfl
    obtain ⟨n, c, b', w', e, _⟩ := FrameDescriptor.header.correct { ({} : FrameDescriptor) with flags := 16480 } (descOf 16480 0 0) b default (fits_le fit).symm
      (by intro n; simp [descOf]) (by intro n; simp [descOf]) (by omega)
    obtain ⟨enc, he⟩ := WritesBlocks.total false { ({} : FrameDescriptor) with flags := 16480, checksum := c } dict 65536 (by decide) (by decide) src.length src (Nat.le_refl _)
    exact ⟨_, _, _, b, b', n, _, w', 4, _, enc, _, _, ⟨⟨_, c0, hi⟩, rfl, rfl⟩, rfl, z, e, he, rfl, fun h => by simp at h, rfl, rfl⟩
end internal.lz4stream
