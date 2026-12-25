import internal.lz4block.lz4block_gen
/-! # The Go code around the decoder and `Fast`

`internal.lz4block.lz4block_gen` is what go2lean makes of the Go files, on each run of `check.py`. Each theorem says that a function
keeps the contract in its comment, `F.spec`, and does not panic, if the assembly keeps the contract in its own. -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len vars nums16 nums32 Run Headed bytes_set)
open Fmt (b)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true

theorem blockHash.correct : blockHash.spec := by
  intro x
  go_verify [blockHash]
go_spec blockHash.correct
theorem checkDecode.correct : checkDecode.spec := by
  intro dst src dict
  go_verify [checkDecode]
go_spec checkDecode.correct
theorem checkFast.correct : checkFast.spec := by
  intro dst src table inUse si stop di anchor
  go_verify [checkFast]
go_spec checkFast.correct

theorem add64 {a b : Int64} (h : -2 ^ 63 ≤ a.toInt + b.toInt) (h' : a.toInt + b.toInt < 2 ^ 63) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem sub64 {a b : Int64} (h : -2 ^ 63 ≤ a.toInt - b.toInt) (h' : a.toInt - b.toInt < 2 ^ 63) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
theorem lt64 {a b : Int64} : a < b ↔ a.toInt < b.toInt := Int64.lt_iff_toInt_lt
theorem le64 {a b : Int64} : a ≤ b ↔ a.toInt ≤ b.toInt := Int64.le_iff_toInt_le
theorem len64 (s : Slice UInt8) : s.len.toInt = s.data.size := Slice.toInt_len s

theorem CompressBlockBound.correct : CompressBlockBound.spec := by
  intro n
  vcgen [CompressBlockBound]
  rename_i h
  have d : (n / 255).toInt = n.toInt / 255 := by
    rw [Int64.toInt_div, show (255 : Int64).toInt = 255 from rfl, Int.tdiv_eq_ediv_of_nonneg h.1]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  have c : (16 : Int64).toInt = 16 := rfl
  have e : (n + n / 255).toInt = n.toInt + n.toInt / 255 := by rw [add64, d] <;> rw [d] <;> omega
  show (n + n / 255 + 16).toInt = _
  rw [add64, e, c] <;> try rw [e, c]
  · simp only [Lz4.Enc.bound]; omega
  all_goals omega
go_spec CompressBlockBound.correct

/-- A hypothesis of this form, without looking inside definitions. -/
macro "⟪" t:term "⟫" : term => `((by with_reducible assumption : $t))

/-! ### `UncompressBlock` -/
/-- What a call that was not on an empty `src` says of the two results. -/
theorem decoded_cases {src dst dict dst' src' dict' : Slice UInt8} {n : Int64} (h : decoded dst src dict dst' src' dict' n) (s : src.data.size ≠ 0) :
    (0 ≤ n.toInt → stands src dst dict dst' n) ∧ (n.toInt < 0 → invalid src dst dict) := by
  have r := h.result
  simp only [bytes_len] at r
  simp only [stands, invalid, s, ite_false]
  cases o : Lz4.Block.decode (bytes dict) dst.data.size (bytes src) with
  | some out => rw [o] at r; exact ⟨fun _ => ⟨out, rfl, r⟩, fun l => by have := r.1; omega⟩
  | none => rw [o] at r; exact ⟨fun l => by have : n.toInt = -1 := r; omega, fun _ => ⟨s, rfl⟩⟩
theorem size_of_len {s : Slice UInt8} (h : s.len = 0) : s.data.size = 0 := by
  have := len64 s; rw [h] at this; simp at this; omega
theorem len_of_size {s : Slice UInt8} (h : s.data.size = 0) : s.len = 0 :=
  Int64.toInt_inj.1 (by rw [len64, h]; rfl)

theorem UncompressBlock.correct : UncompressBlock.spec := by
  intro src dst dict
  vcgen [UncompressBlock]
  all_goals go_auto
  case vc1 _ e => simp only [stands, size_of_len e, ite_true]
  case vc2 _ e _ _ _ _ _ _ d l => exact (decoded_cases d fun z => e (len_of_size z)).1 (by simpa using le64.1 l)
  case vc4 _ e _ _ _ _ _ _ d l _ _ _ =>
    refine (decoded_cases d fun z => e (len_of_size z)).2 ?_
    have := mt le64.2 l
    simp at this ⊢; omega
go_spec UncompressBlock.correct

/-! ### `reset` -/
theorem zeros_size : (Slice.ofList (List.replicate 2048 (0 : UInt32))).data.size = 2048 := Slice.ofList_replicate_data_size _ _ _
theorem zeros_at (i : Nat) : (Slice.ofList (List.replicate 2048 (0 : UInt32))).data.getD i 0 = 0 := by
  rw [show (Slice.ofList (List.replicate 2048 (0 : UInt32))).data.getD i 0 = (Slice.ofList (List.replicate 2048 (0 : UInt32))).data[i]! from Array.getElem!_eq_getD.symm,
    Slice.ofList_replicate_getElem!]
  split <;> rfl
theorem Compressor.reset.correct : Compressor.reset.spec := by
  intro c
  vcgen [Compressor.reset]
  all_goals go_auto
  all_goals have H := ⟪ready _⟫
  case vc1 => exact H.1
  all_goals subst_vars
  case vc2 => exact ⟨by simp, H.2.1, zeros_size⟩
  case vc3 => exact zeros_at
go_spec Compressor.reset.correct

/-! ### `compressChunk` -/
section
variable {dst src dst' src' : Slice UInt8} {v a : Slice UInt16} {t t' : Option (Slice UInt16)} {u u' u2 : Option (Slice UInt32)} {w w' : Slice UInt32}
variable {si di anchor stop si' di' anchor' : Int64} {x : UInt32}
theorem si4 (H : holds dst src t u si di anchor) (c : 0 < si ∧ si = anchor) : 4 ≤ si.toInt := by
  obtain ⟨c, rfl⟩ := c
  exact Bridge.ok_anchor H.2 (by simpa using lt64.1 c)
theorem table_size (H : holds dst src (some v) u si di anchor) : v.data.size = 65536 := by simpa [vars, nums16] using H.2.table
theorem inUse_size (H : holds dst src t (some w) si di anchor) : w.data.size = 2048 := by
  simpa [nums32] using H.2.inUse (nums32 w) (by simp [vars])
theorem idx16 (H : holds dst src (some v) u si di anchor) : (conv (x &&& 65535) : Int64).toInt < (v.data.size : Int) := by
  rw [Bridge.index, table_size H]; omega
theorem idx32 (H : holds dst src t (some w) si di anchor) : (conv ((x &&& 65535) / 32) : Int64).toInt < (w.data.size : Int) := by
  rw [Bridge.word, inUse_size H]; omega
/-- `inUse[h/32] |= 1 << (h%32)` sets no other bit. -/
theorem bit_set (z : w'.data.size = w.data.size) (h : ∀ k : Nat, w'.data[k]! = if k = (conv ((x &&& 65535) / 32) : Int64).toInt.toNat then
      (w.data[(conv ((x &&& 65535) / 32) : Int64).toInt.toNat]! ||| if ((x &&& 65535) % 32).toNat < 32 then (1 : UInt32) <<< UInt32.ofNat ((x &&& 65535) % 32).toNat else 0)
      else w.data[k]!) :
    ∀ i, i ≠ x.toNat % 65536 → (w'.data[i / 32]!).toNat.testBit (i % 32) = true → (w.data[i / 32]!).toNat.testBit (i % 32) = true := by
  intro i ne b
  have q := h (i / 32)
  rw [Bridge.word, Bridge.bit, Int.toNat_natCast] at q
  rw [q] at b
  split at b
  · next eq =>
    rw [ite_eq_left (Nat.mod_lt _ (by decide)), Bridge.setBit _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), ← eq] at b
    simpa [show ¬ x.toNat % 32 = i % 32 by omega] using b
  · exact b
theorem holds_store (H : holds dst src (some v) u si di anchor) (c : 0 < si ∧ si = anchor) (z : a.data.size = v.data.size)
    (h : ∀ k : Nat, a.data[k]! = if k = (conv (x &&& 65535) : Int64).toInt.toNat then conv (si - 2) else v.data[k]!)
    (hu : u' = u ∨ ∃ w w', u = some w ∧ u' = some w' ∧ w'.data.size = w.data.size ∧
      ∀ i, i ≠ x.toNat % 65536 → (w'.data[i / 32]!).toNat.testBit (i % 32) = true → (w.data[i / 32]!).toNat.testBit (i % 32) = true) :
    holds dst src (some a) u' si di anchor := by
  have s4 := si4 H c
  have := si.toInt_lt
  refine ⟨by simp, Bridge.ok_put H.2 (x.toNat % 65536) (conv (si - 2)) ?_ z (fun k => ?_) hu⟩
  · rw [Bridge.conv16, Bridge.sub2 s4]; omega
  · have := h k; rwa [Bridge.index] at this
/-- A call's promise is about `table` and `inUse` before it only by their lengths. -/
theorem chunked_of (h : chunked dst src t u dst' src' t' u2 stop si' di' anchor') (ht : (t.getD default).data.size = v.data.size)
    (hu : u.map (·.data.size) = u'.map (·.data.size)) : chunked dst src (some v) u' dst' src' t' u2 stop si' di' anchor' := by
  obtain ⟨n, c⟩ := h
  refine ⟨n, c.same, c.len, by rw [c.table]; simp [vars, nums16, ht], ?_, c.short, c.ok⟩
  rw [c.inUse]
  have e (o : Option (Slice UInt32)) : (vars dst src t o).inUse.map List.length = o.map (·.data.size) := by cases o <;> simp [vars, nums32]
  have e' (o : Option (Slice UInt32)) : (vars dst src (some v) o).inUse.map List.length = o.map (·.data.size) := by cases o <;> simp [vars, nums32]
  rw [e, e', hu]
end

theorem compressChunk.correct : compressChunk.spec := by
  intro dst src table inUse si stop di anchor
  vcgen [compressChunk]
  all_goals go_auto
  all_goals have H := ⟪((holds _ _ _ _ _ _ _ ∧ _) ∧ _) ∧ _⟫.1.1.1
  all_goals have c := ⟪(0 : Int64) < _ ∧ _ = _⟫
  case vc1 => have := si4 H c; rw [Bridge.sub2 this]; omega
  case vc5 => exact H.1
  all_goals have e := ⟪table = some _⟫
  all_goals subst e
  case vc7 => exact idx16 H
  case vc10 => subst_vars; exact idx32 H
  all_goals have s := ⟪_ ∧ ∀ k : Nat, (Slice.data (α := UInt16) _)[k]! = _⟫
  case vc18 => exact holds_store H c s.1 s.2 (.inl rfl)
  case vc21 => have h := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫; exact chunked_of h s.1 rfl
  all_goals have g := ⟪some _ = some (_ : Slice UInt32)⟫
  all_goals cases g
  all_goals have f := ⟪inUse = some _⟫
  all_goals subst f
  case vc13 => exact idx32 H
  all_goals have s' := ⟪_ ∧ ∀ k : Nat, (Slice.data (α := UInt32) _)[k]! = _⟫
  case vc14 => exact holds_store H c s.1 s.2 (.inr ⟨_, _, rfl, rfl, s'.1, bit_set s'.1 s'.2⟩)
  case vc17 => have h := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫; exact chunked_of h s.1 (congrArg some s'.1)
go_spec compressChunk.correct

/-! ### `compressChunks` and `compressBlockCore` -/
section
variable {dst src dst' src' : Slice UInt8} {t t' : Option (Slice UInt16)} {u u' : Option (Slice UInt32)} {stop si di anchor : Int64}
theorem chunk_keeps (h : chunked dst src t u dst' src' t' u' stop si di anchor) (z : sized t u) :
    dst'.data.size = dst.data.size ∧ src' = src ∧ sized t' u' ∧ (u' = none ↔ u = none) := by
  obtain ⟨n, c⟩ := h
  obtain ⟨_, z1, z2⟩ := z
  have i := c.inUse
  refine ⟨by simpa only [vars, bytes_len] using c.len, Bridge.bytes_inj c.same, ⟨n, ?_, ?_⟩, ?_⟩
  · have := c.table; simp only [vars, nums16, List.length_map, Array.length_toList] at this; exact this.trans z1
  · rintro a rfl
    cases u with
    | none => simp [vars] at i
    | some b => have : a.data.size = b.data.size := by simpa [vars, nums32] using i
                exact this.trans (z2 b rfl)
  · cases u <;> cases u' <;> simp [vars] at i ⊢
theorem chunk_short (h : chunked dst src t u dst' src' t' u' stop si di anchor) (d : di.toInt < 0) : short dst' src' := by
  have := h.2.short d
  have l := h.2.len
  simp only [vars, bytes_len] at this l
  show dst'.data.size < _
  rw [l, Bridge.bytes_inj h.2.same]; exact this
theorem chunk_holds (h : chunked dst src t u dst' src' t' u' stop si di anchor) (d : 0 ≤ di.toInt) :
    holds dst' src' t' u' si di anchor ∧ stop.toInt ≤ si.toInt ∧ si.toInt ≤ 2 * (src'.data.size : Int) := by
  obtain ⟨o, h1, h2⟩ := h.2.ok d
  refine ⟨⟨h.1, o⟩, h1, ?_⟩
  rw [Bridge.bytes_inj h.2.same]; simpa only [vars, bytes_len] using h2
theorem holds_valid (h : holds dst src t u si di anchor) : valid dst src di anchor :=
  ⟨h.2.inv.seqs, by simpa only [vars, bytes_len] using h.2.dile, h.2.anchor0⟩
theorem holds_start (z : sized t u) (h : unset u ∨ ∀ i, i < 65536 → (t.getD default).data.getD i 0 = 0) : holds dst src t u 0 0 0 := by
  obtain ⟨n, z1, z2⟩ := z
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 n
  exact ⟨by simp, Bridge.ok_zero z1 z2 (h.elim .inr .inl)⟩
end

theorem cast_nat (n : Nat) : @NatCast.natCast Int instNatCastInt n = (n : Int) := rfl
theorem ev_to {α : Type} (f : α → Nat) (a : α) (n : Nat) (s : World) : (Variant.ofMeasure (Pred := World → Prop) f).EvalsTo a n s = (f a = n) := by simp
theorem ev_below {α : Type} (f : α → Nat) (a : α) (n : Nat) (s : World) : (Variant.ofMeasure (Pred := World → Prop) f).EvalsBelow a n s = (f a < n) := by
  simp [Variant.evalsBelow_ofMeasure_nat]
macro "tidy" : tactic => `(tactic| (
  all_goals go_zeta
  all_goals (try dsimp only at *)
  all_goals (try simp only [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and, ev_to, ev_below, Lean.Order.CompleteLattice.ofProp_apply, Lean.Order.CompleteLattice.ofProp_prop_eq,
      same, reduceCtorEq, eq_self, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true, Slice.size, cast_nat] at *)
  all_goals (try intros)
  all_goals (repeat' with_reducible apply And.intro)
  all_goals (try intros)
  all_goals go_split_ands
  all_goals (try subst_vars)))

theorem sn_len {src : Slice UInt8} (h : 14 < (src.data.size : Int)) (h' : (src.data.size : Int) < 281474976710656) : (src.len - 14).toInt = src.data.size - 14 := by
  have c : (14 : Int64).toInt = 14 := rfl
  rw [sub64, len64, c] <;> rw [len64, c] <;> omega
theorem next_stop {src : Slice UInt8} {si : Int64} (h : 14 < (src.data.size : Int)) (h' : (src.data.size : Int) < 281474976710656)
    (s0 : 0 ≤ si.toInt) (l : si < src.len - 14) :
    si.toInt < (min (src.len - 14) (si + 65536)).toInt ∧ (min (src.len - 14) (si + 65536)).toInt + 14 ≤ src.data.size := by
  have L := sn_len h h'; have l := lt64.1 l
  have c : (65536 : Int64).toInt = 65536 := rfl
  have a : (si + 65536).toInt = si.toInt + 65536 := by rw [add64, c] <;> rw [c] <;> omega
  rcases Std.min_eq_or (a := src.len - 14) (b := si + 65536) with e | e
  · rw [e]; omega
  · have m : min (src.len - 14) (si + 65536) ≤ src.len - 14 := Std.min_le_left
    have m := le64.1 m
    rw [e] at m ⊢; omega

theorem pos64 {x : Int64} (h : 0 ≤ x) : 0 ≤ x.toInt := by simpa using le64.1 h
theorem compressChunks.correct : compressChunks.spec := by
  intro dst src table inUse si di anchor
  vcgen [compressChunks]
  tidy
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
  all_goals (try with_reducible exact (‹_ → _› : _ → _) ‹_›)
  all_goals (try (have z := ⟪14 < ((Slice.data (α := UInt8) _).size : Int)⟫; have z' := ⟪((Slice.data (α := UInt8) _).size : Int) < 281474976710656⟫))
  all_goals (try have d0 := pos64 ⟪(0 : Int64) ≤ _⟫)
  all_goals (try have H := (⟪0 ≤ Int64.toInt _ → holds _ _ _ _ _ _ _ ∧ _⟫) d0)
  all_goals (try have N := next_stop z z' H.1.2.si0 ⟪_ < Slice.len _ - 14⟫)
  all_goals (try (
    have C := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫
    have K := chunk_keeps C ⟪sized _ _⟫))
  all_goals (try (exact holds_valid (⟪0 ≤ Int64.toInt _ → holds _ _ _ _ _ _ _ ∧ _⟫ ⟪0 ≤ Int64.toInt _⟫).1; done))
  all_goals (try (exact H.1; done))
  all_goals (try (with_reducible exact N.1; done))
  all_goals (try (with_reducible exact N.2; done))
  all_goals (try (
    have l := lt64.1 ⟪_ < Slice.len _ - 14⟫
    simp only [rest]
    rw [ite_eq_right (Int.not_lt.2 d0)]
    split
    · omega
    · next d => have := chunk_holds C (Int.not_lt.1 d); omega
    done))
  all_goals (try (rw [K.1]; assumption; done))
  all_goals (try (exact K.2.1; done))
  all_goals (try (exact K.2.2.1; done))
  all_goals (try (exact K.2.2.2.trans ⟪_ ↔ _⟫; done))
  all_goals (try (exact chunk_short C ⟪_⟫; done))
  all_goals (try (have := chunk_holds C ⟪_⟫; exact ⟨this.1, this.2.2⟩; done))
go_spec compressChunks.correct

theorem unset_ne {u : Option (Slice UInt32)} (h : unset u) : u ≠ none := by obtain ⟨_, rfl, _⟩ := h; simp
theorem sized_mix {t t' : Option (Slice UInt16)} {u u' : Option (Slice UInt32)} (h : sized t u) (h' : sized t' u') : sized t u' := ⟨h.1, h.2.1, h'.2.2⟩
theorem small_len {src : Slice UInt8} (h : (262144 : Int64) ≤ src.len) : 262144 ≤ (src.data.size : Int) := by
  have := le64.1 h; rw [len64] at this; exact this
theorem compressBlockCore.correct : compressBlockCore.spec := by
  intro dst src table inUse
  vcgen [compressBlockCore]
  tidy
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
  all_goals (try with_reducible exact (‹_ → _› : _ → _) ‹_›)
  all_goals (try (have z := ⟪14 < ((Slice.data (α := UInt8) _).size : Int)⟫; have z' := ⟪((Slice.data (α := UInt8) _).size : Int) < 281474976710656⟫))
  all_goals (try have d0 := pos64 ⟪(0 : Int64) ≤ _⟫)
  all_goals (try have H := (⟪0 ≤ Int64.toInt _ → holds _ _ _ _ _ _ _ ∧ _⟫) d0)
  all_goals (try have N := next_stop z z' H.1.2.si0 ⟪_ < Slice.len _ - 14⟫)
  all_goals (try (
    have C := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫
    have K := chunk_keeps C ⟪sized _ _⟫))
  all_goals (try (exact holds_valid (⟪0 ≤ Int64.toInt _ → holds _ _ _ _ _ _ _ ∧ _⟫ ⟪0 ≤ Int64.toInt _⟫).1; done))
  all_goals (try (exact H.1; done))
  all_goals (try (with_reducible exact N.1; done))
  all_goals (try (with_reducible exact N.2; done))
  all_goals (try (
    have l := lt64.1 ⟪_ < Slice.len _ - 14⟫
    simp only [rest]
    rw [ite_eq_right (Int.not_lt.2 d0)]
    split
    · omega
    · next d => have := chunk_holds C (Int.not_lt.1 d); omega
    done))
  all_goals (try (rw [K.1]; assumption; done))
  all_goals (try (exact K.2.1; done))
  all_goals (try (exact K.2.2.1; done))
  all_goals (try (exact K.2.2.2.trans ⟪_ ↔ _⟫; done))
  all_goals (try (exact chunk_short C ⟪_⟫; done))
  all_goals (try (have := chunk_holds C ⟪_⟫; exact ⟨this.1, this.2.2⟩; done))
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
  all_goals (try (have L := small_len ⟪(262144 : Int64) ≤ _⟫))
  all_goals (try (
    have C := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫
    have K := chunk_keeps C ⟪sized _ _⟫
    obtain ⟨K1, K2, K3, K4⟩ := K
    subst K2))
  all_goals (try with_reducible assumption)
  all_goals (try (exact holds_start ⟪_⟫ (.inl ⟪unset _⟫); done))
  all_goals (try (exact ⟨holds_start ⟪_⟫ (.inl ⟪unset _⟫), by show (0 : Int) ≤ _; omega⟩; done))
  all_goals (try (decide; done))
  all_goals (try (show (2048 : Int) + 14 ≤ _; omega; done))
  all_goals (try (exfalso; exact absurd ⟪Int64.toInt 0 < 0⟫ (by decide)))
  all_goals (try have U := unset_ne ⟪unset _⟫)
  all_goals (try (exact K3.1; done))
  all_goals (try (exact ⟨by simp, (show r_1.data.size = _ from ‹_›).trans K3.2.1, fun _ h => by cases h⟩; done))
  all_goals (try (
    have z : r_1.data.size = 65536 := by rw [show r_1.data.size = _ from ‹_›]; exact K3.2.1
    refine holds_start ⟨by simp, z, fun _ h => by cases h⟩ (.inr fun i hi => ?_)
    have := (⟪∀ k : Nat, k < _ → (Slice.data (α := UInt16) _)[k]! = 0⟫) i (by have := K3.2.1; simp only [Option.getD_some'] at this; omega)
    rwa [Array.getElem!_eq_getD] at this
    done))
  all_goals (try (show (0 : Int) ≤ _; omega; done))
  all_goals (try (omega; done))
  all_goals (try (first | assumption | rfl; done))
  all_goals (try (exact sized_mix ⟪sized _ _⟫ K3; done))
  all_goals (try (exact fun e => U (K4.1 e); done))
  all_goals (try (exact fun e => U (K4.1 (⟪_ = none ↔ _ = none⟫.1 e)); done))
  all_goals (try (exact fun e => U (⟪_ = none ↔ _ = none⟫.1 e); done))
  all_goals (try (exact (chunk_holds C ⟪_⟫).1; done))
  all_goals (try (exact (chunk_holds C ⟪_⟫).2.2; done))
  all_goals (try (exact (⟪Int64.toInt _ < 0 → _⟫) ⟪_⟫; done))
  all_goals (try (exact (⟪0 ≤ Int64.toInt _ → _⟫) ⟪_⟫; done))
go_spec compressBlockCore.correct

/-! ### What the steps of `CompressBlock` do -/
/-- `dst[:n]` is a block but for the last literals. -/
def heads (d src : Slice UInt8) (n anchor : Int64) : Prop := 0 ≤ n.toInt ∧ 0 ≤ anchor.toInt ∧ Headed (bytes d) (bytes src) n.toInt.toNat anchor.toInt.toNat

theorem conv8 (x : Int64) : (conv x : UInt8).toNat = (x.toInt % 256).toNat := by
  have h : (conv x : UInt8) = UInt8.ofInt x.toInt := rfl
  rw [h]; simp [UInt8.ofInt, UInt8.toNat_ofNat']; omega
theorem byte_small {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 256) : (conv x : UInt8).toBitVec = b x.toInt.toNat := by
  apply BitVec.eq_of_toNat_eq
  show (conv x : UInt8).toNat = _
  rw [conv8]; simp only [b, BitVec.toNat_ofNat]; omega
theorem byte_shift {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 15) : (conv (x <<< 4) : UInt8).toBitVec = b (x.toInt.toNat * 16) := by
  have all : ∀ k : Fin 15, (conv ((Int64.ofNat k) <<< 4) : UInt8).toBitVec = b (k * 16) := by decide
  have e : x = Int64.ofNat x.toInt.toNat := by
    apply Int64.toInt_inj.1; simp only [Int64.toInt_ofNat', Int64.size]; rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have := all ⟨x.toInt.toNat, by omega⟩
  rw [e]; simpa only [← e] using this

variable {d d0 dst a src : Slice UInt8} {n an r left i : Int64}
theorem nonneg (h : ¬ n < 0) : 0 ≤ n.toInt := by have h := mt lt64.2 h; have : ¬ n.toInt < (0 : Int) := h; omega
theorem room (h : ¬ d.len ≤ n) : n.toInt < d.data.size := by have h := mt le64.2 h; rw [len64] at h; omega

theorem short_cap (p : bounded src.len r) {q : Bool} (h : (decide (d0.len < r) && q) = true) (e : (d.data.size : Int) = d0.data.size) : short d src := by
  have h := lt64.1 (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1)
  have p : r.toInt = Lz4.Enc.bound src.len.toInt.toNat := p
  rw [len64] at h p
  rw [show ((src.data.size : Int)).toNat = src.data.size from rfl] at p
  show d.data.size < _; omega
theorem short_valid (v : valid d src n an) (h : d.len ≤ n) : short d src := by
  have h := le64.1 h; rw [len64] at h
  have := Bridge.short_core (d := bytes d) v.1 (by rw [List.length_take, bytes_len]; omega)
  show d.data.size < _; simpa only [bytes_len] using this
theorem short_run (v : run d src n an left) (h : d.len ≤ n) : short d src := by
  have h := le64.1 h; rw [len64] at h
  show d.data.size < _; simpa only [bytes_len] using Bridge.short_run v (by rw [bytes_len]; exact h)

theorem lit_len (v : valid d src n an) (z : (src.data.size : Int) < 281474976710656) : (src.len - an).toInt = src.data.size - an.toInt ∧ an.toInt ≤ src.data.size := by
  have := v.1.le; rw [bytes_len] at this; have := v.2.2
  exact ⟨by rw [sub64, len64] <;> rw [len64] <;> omega, by omega⟩

theorem heads_small (v : valid d src n an) (n0 : 0 ≤ n.toInt) (h : ¬ d.len ≤ n) (l : src.len - an < 15) (z : (src.data.size : Int) < 281474976710656)
    (z' : (d.data.size : Int) < 281474976710656)
    (e : a.data.size = d.data.size) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then conv ((src.len - an) <<< 4) else d.data[k]!) :
    heads a src (n + 1) an := by
  have ⟨L, le⟩ := lit_len v z; have h := room h
  have l : (src.len - an).toInt < 15 := lt64.1 l
  have a0 := v.2.2
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  refine ⟨by omega, v.2.2, ?_⟩
  rw [bytes_set e s, byte_shift (by omega) l, n1, L, show (n.toInt + 1).toNat = n.toInt.toNat + 1 by omega,
    show ((src.data.size : Int) - an.toInt).toNat = (bytes src).length - an.toInt.toNat by rw [bytes_len]; omega]
  exact Bridge.headed_small v.1 rfl (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)

theorem heads_run (v : run d src n an left) (h : ¬ d.len ≤ n) (l : True → ¬ (255 ≤ left ∧ n < d.len)) (z' : (d.data.size : Int) < 281474976710656)
    (e : a.data.size = d.data.size) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then conv left else d.data[k]!) :
    heads a src (n + 1) an := by
  have h := room h
  have ⟨n0, a0, l0, _⟩ := v
  have l : left.toInt < 255 := by
    apply Int.not_le.1; intro c
    exact l trivial ⟨le64.2 c, lt64.2 (by rw [len64]; exact h)⟩
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  refine ⟨by omega, a0, ?_⟩
  rw [bytes_set e s, byte_small l0 (by omega), n1, show (n.toInt + 1).toNat = n.toInt.toNat + 1 by omega]
  exact Bridge.run_end v (by rw [bytes_len]; exact h) l

theorem run_first (v : valid d src n an) (n0 : 0 ≤ n.toInt) (h : ¬ d.len ≤ n) (l : ¬ src.len - an < 15) (z : (src.data.size : Int) < 281474976710656)
    (z' : (d.data.size : Int) < 281474976710656)
    (e : a.data.size = d.data.size) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then 240 else d.data[k]!) :
    run a src (n + 1) an (src.len - an - 15) := by
  have ⟨L, le⟩ := lit_len v z; have h := room h; have a0 := v.2.2
  have l := mt lt64.2 l
  have l : ¬ (src.len - an).toInt < 15 := l
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  have L1 : (src.len - an - 15).toInt = src.data.size - an.toInt - 15 := by
    have c : (15 : Int64).toInt = 15 := rfl
    rw [sub64, L, c] <;> rw [L, c] <;> omega
  have := Bridge.run_start v.1 (rfl : _ = (bytes d).take n.toInt.toNat) (by rw [bytes_len]; omega) (by rw [bytes_len]; omega)
  show Run _ _ _ _ _
  rw [bytes_set e s, n1, L1]
  rw [bytes_len, show ((n.toInt.toNat + 1 : Nat) : Int) = n.toInt + 1 by omega, show ((an.toInt.toNat : Nat) : Int) = an.toInt by omega,
    show ((src.data.size - an.toInt.toNat - 15 : Nat) : Int) = src.data.size - an.toInt - 15 by omega] at this
  exact this

theorem run_next (v : run d src n an left) (h : n < d.len) (l : 255 ≤ left) (z' : (d.data.size : Int) < 281474976710656)
    (e : a.data.size = d.data.size) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then 255 else d.data[k]!) :
    run a src (n + 1) an (left - 255) ∧ (left - 255).toInt.toNat < left.toInt.toNat := by
  have h := lt64.1 h; rw [len64] at h
  have l : 255 ≤ left.toInt := le64.1 l
  have ⟨n0, a0, l0, _⟩ := v
  have n1 : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  have hi := left.toInt_lt
  have l1 : (left - 255).toInt = left.toInt - 255 := sub64 (by simp; omega) (by simp; omega)
  refine ⟨?_, by omega⟩
  show Run _ _ _ _ _
  rw [bytes_set e s, n1, l1]
  exact Bridge.run_step v (by rw [bytes_len]; exact h) l

theorem heads_sizes (v : heads d src n an) : n.toInt ≤ d.data.size ∧ an.toInt ≤ src.data.size := by
  obtain ⟨n0, a0, h, enc, s, _⟩ := v
  have := s.le; rw [bytes_len] at this h; omega
theorem end_len (v : heads d src n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656) :
    (n + src.len - an).toInt = n.toInt + src.data.size - an.toInt := by
  have := heads_sizes v; have := v.1; have := v.2.1
  have e : (n + src.len).toInt = n.toInt + src.data.size := by rw [add64, len64] <;> rw [len64] <;> omega
  rw [sub64, e] <;> rw [e] <;> omega
theorem short_heads (v : heads d src n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (h : d.len < n + src.len - an) : short d src := by
  have h := lt64.1 h; rw [len64, end_len v z z'] at h
  have := heads_sizes v
  show d.data.size < _; simpa only [bytes_len] using Bridge.short_headed v.2.2 (by rw [bytes_len, bytes_len]; have := v.1; have := v.2.1; omega)
theorem fits (v : heads d src n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (h : ¬ d.len < n + src.len - an) : n.toInt + src.data.size - an.toInt ≤ d.data.size := by
  have h := mt lt64.2 h; rw [len64, end_len v z z'] at h; omega
/-- `d` is `d0` with `src[an:]` copied to `n`. -/
def copied (d d0 src : Slice UInt8) (n an : Int64) : Prop := d.data.size = d0.data.size ∧
  ∀ k : Nat, d.data[k]! = if n.toInt.toNat ≤ k ∧ k < n.toInt.toNat + (src.data.size - an.toInt.toNat) then src.data[an.toInt.toNat + k - n.toInt.toNat]! else d0.data[k]!
/-- What `copy(dst[di:di+len(src)-anchor], src[anchor:])` does, from its parts. -/
theorem copied_of {part tail r : Slice UInt8} {hi : Int64} (v : heads d src n an) (hh : hi.toInt = n.toInt + src.data.size - an.toInt)
    (pz : (part.data.size : Int) = hi.toInt - n.toInt) (tz : (tail.data.size : Int) = src.len.toInt - an.toInt)
    (tv : ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (rv : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (az : a.data.size = d.data.size) (av : ∀ k : Nat, a.data[k]! = if n.toInt.toNat ≤ k ∧ k < hi.toInt.toNat then r.data[k - n.toInt.toNat]! else d.data[k]!) :
    copied a d src n an := by
  have := heads_sizes v; have := v.1; have := v.2.1
  rw [len64] at tz
  refine ⟨az, fun k => ?_⟩
  rw [av]
  by_cases c : n.toInt.toNat ≤ k ∧ k < hi.toInt.toNat
  · rw [ite_eq_left c, ite_eq_left (by omega), rv _ (by omega), ite_eq_left (by omega), tv _ (by omega)]; congr 1; omega
  · rw [ite_eq_right c, ite_eq_right (by omega)]
theorem block_end (v : heads d src n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (h : ¬ d.len < n + src.len - an) (hi : i.toInt = src.data.size - an.toInt) (c : copied a d src n an) (n1 : 0 < n.toInt) :
    block a src (n + i) ∧ 0 < (n + i).toInt := by
  have f := fits v z z' h; have ⟨s1, s2⟩ := heads_sizes v; have a0 := v.2.1
  have e : (n + i).toInt = n.toInt + (src.data.size - an.toInt) := by rw [add64, hi] <;> rw [hi] <;> omega
  refine ⟨⟨?_, by rw [e, c.1]; omega⟩, by omega⟩
  rw [e, show (n.toInt + (src.data.size - an.toInt)).toNat = n.toInt.toNat + ((bytes src).length - an.toInt.toNat) by rw [bytes_len]; omega]
  apply Bridge.headed_block v.2.2
  rw [bytes_len]
  exact Bridge.bytes_copied c.1 (by omega) (by omega) c.2
theorem valid_zero : valid d src 0 0 := ⟨by simpa using Lz4.Enc.Seqs.nil, Int.natCast_nonneg _, by decide⟩

/-! ### The three ways to return -/
theorem ret_nil {A B C S : Prop} (h : A) (s : S) : A ∧ (0 < Int64.toInt 0 → B) ∧ (False ∨ C → S) := ⟨h, fun x => absurd x (by decide), fun _ => s⟩
theorem ret_err {A B C X S : Prop} (h : A) (s : S) : A ∧ (False ∧ X → B) ∧ (C → S) := ⟨h, fun x => x.1.elim, fun _ => s⟩
theorem ret_block {A B S : Prop} {m : Int} (h : A) (s : B ∧ 0 < m) : A ∧ (0 < m → B) ∧ (False ∨ m ≤ 0 → S) :=
  ⟨h, fun _ => s.1, fun x => absurd s.2 (Int.not_lt.2 (x.resolve_left id))⟩

/-! ### `CompressBlock` -/
section
variable {d d0 dst a src part tail r : Slice UInt8} {n an x left i hi : Int64} {t : Option (Slice UInt16)} {u : Option (Slice UInt32)}
theorem ready_of (S : sized t u) (h : ¬ u = none) {dict : Slice UInt8} {dd : Option dictData} :
    ready (some { table := t.getD default, inUse := u.getD default, dict := dict, dictData := dd }) := by
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 h
  exact ⟨by simp, S.2.1, S.2.2 w rfl⟩
theorem sized_of {c : Compressor} (h : ready (some c)) : sized (some c.table) (some c.inUse) :=
  ⟨by simp, h.2.1, fun u e => by cases e; exact h.2.2⟩
/-- After the last byte of the length of the literals. -/
theorem heads_small' (v : valid d src n an) (n0 : 0 ≤ n.toInt) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656)
    (l : src.len - an < 15) (h : ¬ d.len ≤ n) (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then conv ((src.len - an) <<< 4) else d.data[k]!)
    (e : a.data.size = d.data.size) : heads a src (n + 1) an := heads_small v n0 h l z z' e s
theorem heads_run' (v : run d src n an left) (z' : (d.data.size : Int) < 281474976710656) (l : ¬ (255 ≤ left ∧ n < d.len)) (h : ¬ d.len ≤ n)
    (s : ∀ k : Nat, a.data[k]! = if k = n.toInt.toNat then conv left else d.data[k]!) (e : a.data.size = d.data.size) : heads a src (n + 1) an :=
  heads_run v h (fun _ => l) z' e s
theorem heads_bounds (v : heads d src n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656) :
    0 ≤ n.toInt ∧ 0 ≤ an.toInt ∧ an.toInt ≤ src.len.toInt ∧ (n + src.len - an).toInt = n.toInt + src.data.size - an.toInt ∧ n.toInt ≤ (n + src.len - an).toInt := by
  have := heads_sizes v; have e := end_len v z z'
  refine ⟨v.1, v.2.1, by rw [len64]; exact this.2, e, by omega⟩
theorem left_down (l : 255 ≤ left) : (left - 255).toInt.toNat < left.toInt.toNat := by
  have l : 255 ≤ left.toInt := le64.1 l
  have := left.toInt_lt
  have : (left - 255).toInt = left.toInt - 255 := sub64 (by simp; omega) (by simp; omega)
  omega
theorem succ_pos (n0 : 0 ≤ n.toInt) (h : ¬ d.len ≤ n) (z' : (d.data.size : Int) < 281474976710656) : 0 < (n + 1).toInt := by
  have := room h
  have e : (n + 1).toInt = n.toInt + 1 := add64 (by simp; omega) (by simp; omega)
  omega
theorem block_end' (v : heads d src n an) (z : (src.data.size : Int) < 281474976710656) (z' : (d.data.size : Int) < 281474976710656) (n1 : 0 < n.toInt)
    (h : ¬ d.len < n + src.len - an)
    (pz : (part.data.size : Int) = (n + src.len - an).toInt - n.toInt) (tz : (tail.data.size : Int) = src.len.toInt - an.toInt)
    (hi : i.toInt = (min part.data.size tail.data.size : Nat))
    (tv : ∀ k : Nat, k < tail.data.size → tail.data[k]! = src.data[an.toInt.toNat + k]!)
    (rv : ∀ k : Nat, k < part.data.size → r.data[k]! = if k < tail.data.size then tail.data[k]! else part.data[k]!)
    (av : ∀ k : Nat, a.data[k]! = if n.toInt.toNat ≤ k ∧ k < (n + src.len - an).toInt.toNat then r.data[k - n.toInt.toNat]! else d.data[k]!)
    (az : a.data.size = d.data.size) : block a src (n + i) ∧ 0 < (n + i).toInt := by
  have B := heads_bounds v z z'
  refine block_end v z z' h ?_ (copied_of v B.2.2.2.1 pz tz tv rv az av) n1
  have L := len64 src
  omega
end

set_option hygiene false in
macro "short_cases" : tactic => `(tactic| first
  | exact (⟪Int64.toInt _ < 0 → short _ _⟫) (by simpa using lt64.1 ⟪_ < (0 : Int64)⟫)
  | exact short_cap ⟪bounded _ _⟫ ⟪(decide _ && _) = true⟫ (by omega)
  | exact short_run R ⟪_⟫
  | exact short_valid V ⟪_⟫
  | exact short_heads H ⟪_⟫ (by omega) ⟪_⟫
  | exact absurd B.2 (Int.not_lt.2 ⟪_⟫))

theorem Compressor.CompressBlock.correct : Compressor.CompressBlock.spec := by
  intro c src dst
  vcgen [Compressor.CompressBlock]
  tidy
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
  all_goals (try omega)
  all_goals (try (exfalso; exact absurd ⟪0 < Int64.toInt 0⟫ (by decide)))
  all_goals (try (rw [len64]; omega; done))
  all_goals (try (exact (⟪ready r⟫).1; done))
  all_goals (try (have := lt64.1 ⟪(14 : Int64) < _⟫; rw [len64] at this; exact this; done))
  all_goals (try (
    have e := ⟪some (_ : Compressor) = some _⟫
    obtain rfl := Option.some.inj e
    first | exact sized_of ⟪ready (some _)⟫ | exact ⟨_, rfl, ⟪cleared (some _)⟫⟩
    done))
  -- The compressor.
  all_goals (try (
    obtain rfl := Option.some.inj ⟪some _ = some v⟫
    exact ready_of ⟪sized _ _⟫ ⟪¬ _ = none⟫))
  -- What dst holds at each point.
  all_goals (first
    | (have V := (⟪0 ≤ Int64.toInt _ → valid _ _ _ _⟫) (nonneg ⟪¬ _ < (0 : Int64)⟫); have N := nonneg ⟪¬ _ < (0 : Int64)⟫)
    | (have V : valid dst src 0 0 := valid_zero; have N : 0 ≤ (0 : Int64).toInt := by decide)
    | skip)
  all_goals (try have R := ⟪run _ _ _ _ _⟫)
  all_goals (try have R0 := R.1)
  all_goals (first
    | (have H := heads_run' R (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; have P := succ_pos R.1 ⟪_⟫ (by omega))
    | (have H := heads_small' V N ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; have P := succ_pos N ⟪_⟫ (by omega))
    | skip)
  all_goals (try have O := heads_bounds H ⟪_⟫ (by omega))
  all_goals (try have B := block_end' H ⟪_⟫ (by omega) P ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try exact B.1)
  all_goals (try short_cases)
  all_goals (try omega)
  all_goals (try with_reducible exact R.1)
  all_goals (try with_reducible exact room ⟪_⟫)
  all_goals (try exact (run_next R ⟪_⟫ ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫).1)
  all_goals (try exact run_first V N ⟪_⟫ ⟪_⟫ ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫)
  all_goals (try (have F := fits H ⟪_⟫ (by omega) ⟪_⟫; have O4 := O.2.2.2.1; omega))
  all_goals (try (rw [len64]; omega))
  all_goals (try (have := lt64.1 ⟪di < _⟫; rwa [len64] at this; done))
  all_goals (try (exact left_down ⟪(255 : Int64) ≤ _⟫; done))
go_spec Compressor.CompressBlock.correct
end internal.lz4block

#print axioms internal.lz4block.UncompressBlock.correct
#print axioms internal.lz4block.Compressor.CompressBlock.correct
