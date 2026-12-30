import Lz4.Go.Descriptor
/-! # `FrameDescriptor.header` writes the header of a frame -/
open Go2Lean Std.WP
open Fmt (le le_length le_mod Desc)
open Bridge (bytes bytes_len)
open internal.lz4block (add64 zero64 len64 cast_nat)
open Lz4.Block (Byte)
namespace internal.lz4stream
set_option maxHeartbeats 1600000
set_option experimental.vcgen true
theorem bytesOf_le (k v : Nat) : (Binary.bytesOf false k v).map (·.toBitVec) = le k v := by
  have h := le_value (Binary.bytesOf false k v)
  have e := Binary.valueOf_take_bytesOf false k v []
  rw [List.append_nil, List.take_of_length_le (by rw [Binary.length_bytesOf]; omega)] at e
  have e : Binary.leValue (Binary.bytesOf false k v) = v % 256 ^ k := e
  rw [Binary.length_bytesOf, e, le_mod] at h; exact h.symm
/-- `b` starts with `l`. -/
def Starts (b : Slice UInt8) (l : List Byte) : Prop := (bytes b).take l.length = l
theorem bytes_put {b r : Slice UInt8} {k v : Nat} (h : r.data.toList = Binary.bytesOf false k v ++ b.data.toList.drop k) : bytes r = le k v ++ (bytes b).drop k := by
  rw [bytes, h, List.map_append, bytesOf_le, List.map_drop]; rfl
theorem starts_put {b r : Slice UInt8} {k v : Nat} (h : r.data.toList = Binary.bytesOf false k v ++ b.data.toList.drop k) : Starts r (le k v) := by
  rw [Starts, bytes_put h, List.take_left]
/-- `Put(b[o:], v)`, for what follows `l`. -/
theorem starts_add {b x r b' : Slice UInt8} {l : List Byte} {o : Int64} {k v : Nat} (s : Starts b l) (h : r.data.toList = Binary.bytesOf false k v ++ x.data.toList.drop k)
    (rz : r.data.size = x.data.size) (hb : ∀ i : Nat, b'.data[i]! = if o.toInt.toNat ≤ i ∧ i < b.len.toInt.toNat then r.data[i - o.toInt.toNat]! else b.data[i]!)
    (xz : (x.data.size : Int) = b.len.toInt - o.toInt) (z : b'.data.size = b.data.size) (e : o.toInt = (l.length : Int)) (_ : l.length ≤ b.data.size) : Starts b' (l ++ le k v) := by
  rw [len64] at xz
  rw [e, len64, Int.toNat_natCast, Int.toNat_natCast] at hb
  have := xxh32.bytes_splice (n := l.length) z (by omega) hb
  rw [Starts, this, s, bytes_put h, ← List.append_assoc, List.take_left]
/-- The flags say which fields there are. -/
theorem fields_eq {f size id : Nat} {d : Desc} (hf : le 2 f = [Fmt.b d.flg, Fmt.b (16 * d.maxCode)]) (hs : ∀ n ∈ d.size, n = size) (hi : ∀ n ∈ d.dictID, n = id) :
    d.fields = le 2 f ++ ((if f / 8 % 2 = 0 then [] else le 8 size) ++ if f % 2 = 0 then [] else le 4 id) := by
  have u : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have h := hf
  simp only [le, List.cons.injEq] at h
  have h := Fmt.b_inj h.1
  simp only [Desc.flg] at h
  have := u (!d.linked); have := u d.blockSums; have := u d.contentSum; have := u d.size.isSome; have := u d.dictID.isSome
  have h8 : f / 8 % 2 = d.size.isSome.toNat := by omega
  have h1 : f % 2 = d.dictID.isSome.toNat := by omega
  have e8 : d.size.elim [] (le 8) = if f / 8 % 2 = 0 then [] else le 8 size := by
    rw [h8]; cases c : d.size with
    | none => rfl
    | some n => rw [hs n c]; rfl
  have e1 : d.dictID.elim [] (le 4) = if f % 2 = 0 then [] else le 4 id := by
    rw [h1]; cases c : d.dictID with
    | none => rfl
    | some n => rw [hi n c]; rfl
  rw [hf, ← e8, ← e1]; rfl
/-- What `header` returns. -/
structure Wrote (fd : FrameDescriptor) (size : Nat) (d : Desc) (n : Int64) (fd' : Option FrameDescriptor) (b : Slice UInt8) : Prop where
  len : n.toInt = (d.header.length : Int)
  same : ∃ c, fd' = some { fd with checksum := c }
  size : b.data.size = size
  starts : (bytes b).take d.header.length = d.header
theorem wrote_of {fd : FrameDescriptor} {d : Desc} {b a b' : Slice UInt8} {F : List Byte} {o n : Int64} {r : UInt32} {size : Nat} (s : Starts b (le 4 0x184D2204 ++ F)) (E : d.fields = F)
    (C : xxh32.checks a r) (hb : ∀ i : Nat, b'.data[i]! = if i = o.toInt.toNat then conv (r >>> 8) else b.data[i]!)
    (az : a.data.size = F.length) (av : ∀ k : Nat, k < a.data.size → a.data[k]! = b.data[(4 : Int64).toInt.toNat + k]!) (z : b'.data.size = b.data.size) (sz : b.data.size = size)
    (e : o.toInt = 4 + (F.length : Int)) (l : 4 + F.length < size) (en : n.toInt = 5 + (F.length : Int)) :
    Wrote fd size d n (some { fd with checksum := conv (r >>> 8) }) b' := by
  have L : (le 4 0x184D2204 ++ F).length = 4 + F.length := by rw [List.length_append, le_length]
  have t4 : (4 : Int64).toInt.toNat = 4 := rfl
  rw [t4] at av
  have A : bytes a = F := by
    rw [bytes_part az (by omega) av]
    have : ((bytes b).take (4 + F.length)).drop 4 = F := by rw [← L, s]; exact List.drop_left' (le_length ..)
    rwa [List.drop_take, Nat.add_sub_cancel_left] at this
  have H : d.header = (le 4 0x184D2204 ++ F) ++ [(conv (r >>> 8) : UInt8).toBitVec] := by
    rw [xxh32.conv_8, C, A, Desc.header, E, List.append_assoc]
  have HL : d.header.length = 4 + F.length + 1 := by rw [H, List.length_append, L]; rfl
  rw [show o.toInt.toNat = 4 + F.length by omega] at hb
  refine ⟨by omega, ⟨_, rfl⟩, by omega, ?_⟩
  rw [HL, Bridge.bytes_set z hb, Bridge.take_set (by rw [bytes_len]; omega), ← L, s, H]
theorem legacy_spec {fd : FrameDescriptor} {b : Slice UInt8} (z : 4 ≤ b.data.size) :
    ⦃ fun _ => True ⦄ FrameDescriptor.header (some fd) b true ⦃ fun r _ => r.1.toInt = 4 ∧ r.2.1 = some fd ∧ r.2.2.data.size = b.data.size ∧ (bytes r.2.2).take 4 = le 4 0x184C2102 ⦄ := by
  unfold FrameDescriptor.header
  vcgen
  all_goals (try simp only [cast_nat] at *)
  all_goals first
    | exact z
    | rfl
    | exact ⟪_ ∧ _⟫.1
    | exact starts_put ⟪_ ∧ _⟫.2
/-- A length, of bytes that are written one field after another. -/
macro "num" : tactic => `(tactic| (simp only [List.length_append, le_length]; first | rfl | omega))
theorem header_spec {fd : FrameDescriptor} {b : Slice UInt8} {d : Desc} (z : 19 ≤ b.data.size) (hf : le 2 fd.flags.toNat = [Fmt.b d.flg, Fmt.b (16 * d.maxCode)])
    (hs : ∀ n ∈ d.size, n = fd.contentSize.toNat) (hi : ∀ n ∈ d.dictID, n = fd.dictID.toNat) :
    ⦃ fun _ => True ⦄ FrameDescriptor.header (some fd) b false ⦃ fun r _ => Wrote fd b.data.size d r.1 r.2.1 r.2.2 ⦄ := by
  have E := fields_eq hf hs hi
  have t4 : (4 : Int64).toInt = 4 := rfl
  have t6 : (6 : Int64).toInt = 6 := rfl
  have t10 : (10 : Int64).toInt = 10 := rfl
  have t14 : (14 : Int64).toInt = 14 := rfl
  have t18 : (18 : Int64).toInt = 18 := rfl
  have u10 : ((6 : Int64) + 4).toInt = 10 := rfl
  have u14 : ((6 : Int64) + 8).toInt = 14 := rfl
  have u18 : ((6 : Int64) + 8 + 4).toInt = 18 := rfl
  have LT := b.size_lt
  unfold FrameDescriptor.header descriptorChecksum
  simp only [Ptr.get, Ptr.modify, DescriptorFlags.Size, DescriptorFlags.DictID, pure_bind, liftM_pure, decide_eq_true_eq]
  vcgen
  all_goals (try simp only [cast_nat, size_bit] at *)
  all_goals (try simp only [dict_bit] at *)
  all_goals go_split_ands
  all_goals (try omega)
  all_goals (try (simp only [len64] at *; omega))
  all_goals (
    have S := starts_put ⟪_ = Binary.bytesOf false 4 (UInt32.toNat 407708164) ++ _⟫
    have S := starts_add S ⟪_ = Binary.bytesOf false 2 _ ++ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (by num) (by num)
    try have S := starts_add S ⟪_ = Binary.bytesOf false 8 _ ++ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (by num) (by num)
    try have S := starts_add S ⟪_ = Binary.bytesOf false 4 fd.dictID.toNat ++ _⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ (by num) (by num)
    by_cases h8 : fd.flags.toNat / 8 % 2 = 0 <;> by_cases h1 : fd.flags.toNat % 2 = 0 <;> first
      | contradiction
      | (try simp only [List.append_assoc] at S
         simp only [h8, h1, ite_true, ite_false, List.append_nil, List.nil_append] at E
         exact wrote_of S E ⟪xxh32.checks _ _⟫ ⟪_⟫ (by num) ⟪_⟫ ⟪_⟫ (by omega) (by num) (by num) (by num)))
/-- A triple, as what the call returns. -/
theorem returns {α : Type} {x : GoIO α} {Q : α → Prop} (h : ⦃ fun _ => True ⦄ x ⦃ fun r _ => Q r ⦄) (w : World) : ∃ r w', x w = .ok (r, w') ∧ Q r := by
  obtain ⟨r, e, q⟩ := GoIO.ok_of_triple (P := True) h trivial w
  have e : (fun p => p.1) <$> x w = .ok r := e
  cases c : x w with
  | error _ => rw [c] at e; cases e
  | ok v => rw [c] at e; cases e; exact ⟨_, _, rfl, q⟩
theorem FrameDescriptor.header.legacy (fd : FrameDescriptor) (b : Slice UInt8) (w : World) (z : 4 ≤ b.data.size) :
    ∃ b' w', FrameDescriptor.header (some fd) b true w = .ok ((4, some fd, b'), w') ∧ b'.data.size = b.data.size ∧ (bytes b').take 4 = le 4 0x184C2102 := by
  obtain ⟨⟨n, fd', b'⟩, w', e, h1, h2, h3, h4⟩ := returns (legacy_spec (fd := fd) z) w
  cases h2; obtain rfl : n = 4 := Int64.toInt_inj.1 h1
  exact ⟨b', w', e, h3, h4⟩
theorem FrameDescriptor.header.correct (fd : FrameDescriptor) (d : Desc) (b : Slice UInt8) (w : World) (hf : le 2 fd.flags.toNat = [Fmt.b d.flg, Fmt.b (16 * d.maxCode)])
    (hs : ∀ n ∈ d.size, n = fd.contentSize.toNat) (hi : ∀ n ∈ d.dictID, n = fd.dictID.toNat) (z : 19 ≤ b.data.size) :
    ∃ n c b' w', FrameDescriptor.header (some fd) b false w = .ok ((n, some { fd with checksum := c }, b'), w') ∧ n.toInt = d.header.length ∧
      b'.data.size = b.data.size ∧ (bytes b').take d.header.length = d.header := by
  obtain ⟨⟨n, _, b'⟩, w', e, h1, ⟨c, rfl⟩, h3, h4⟩ := returns (header_spec z hf hs hi) w
  exact ⟨n, c, b', w', e, h1, h3, h4⟩
end internal.lz4stream
