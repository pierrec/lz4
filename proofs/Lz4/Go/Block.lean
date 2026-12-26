import Lz4.Go.Common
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
  intro dst src table inUse
  go_verify [checkFast]
go_spec checkFast.correct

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
  tidy
  case vc3 => simp only [stands, size_of_len ⟪_ = _⟫, ite_true]
  all_goals have D := ⟪decoded _ _ _ _ _ _ _⟫
  all_goals have r := decoded_cases D fun z => ⟪¬ _ = _⟫ (len_of_size z)
  all_goals first
    | exact congrArg Int.ofNat (by simpa only [bytes_len] using D.len)
    | exact Bridge.bytes_inj D.sameSrc
    | exact Bridge.bytes_inj D.sameDict
    | exact r.1 (le64.1 ⟪_ ≤ _⟫)
    | exact r.2 (Int.not_le.1 (mt le64.2 ⟪¬ _ ≤ _⟫))
    | go_auto
go_spec UncompressBlock.correct

/-! ### `reset` -/
theorem zeros_size : (Slice.ofList (List.replicate 2048 (0 : UInt32))).data.size = 2048 := Slice.ofList_replicate_data_size _ _ _
theorem zeros_at (i : Nat) : (Slice.ofList (List.replicate 2048 (0 : UInt32))).data[i]! = 0 := by
  rw [Slice.ofList_replicate_getElem!]; split <;> rfl
theorem Compressor.reset.correct : Compressor.reset.spec := by
  intro c
  vcgen [Compressor.reset]
  all_goals go_auto
  all_goals have H := ⟪ready _⟫
  case vc1 => exact H.1
  all_goals subst_vars
  case vc2 => exact ⟨by simp, H.2.1, zeros_size⟩
  case vc3 => exact zeros_at
  case vc4 => exact ⟨rfl, rfl⟩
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
  -- If inUse is not nil: 13 to 18.
  all_goals (try (cases ⟪some _ = some (_ : Slice UInt32)⟫; have f := ⟪inUse = some _⟫; subst f))
  case vc13 => exact idx32 H
  all_goals (try have s' := ⟪_ ∧ ∀ k : Nat, (Slice.data (α := UInt32) _)[k]! = _⟫)
  case vc14 => exact holds_store H c s.1 s.2 (.inr ⟨_, _, rfl, rfl, s'.1, bit_set s'.1 s'.2⟩)
  case vc18 => have h := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫; exact chunked_of h s.1 (congrArg some s'.1)
  -- If it is nil.
  case vc19 => exact holds_store H c s.1 s.2 (.inl rfl)
  case vc23 => have h := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫; exact chunked_of h s.1 rfl
go_spec compressChunk.correct

/-! ### `compressBlockCore` -/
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
theorem holds_start (z : sized t u) (h : unset u ∨ ∀ i, i < 65536 → (t.getD default).data[i]! = 0) : holds dst src t u 0 0 0 := by
  obtain ⟨n, z1, z2⟩ := z
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 n
  exact ⟨by simp, Bridge.ok_zero z1 z2 (h.elim .inr .inl)⟩
end

/-- Both are short, if they are together. -/
theorem shorts {a b : Nat} (h : (a : Int) + b < 281474976710624) : (a : Int) < 281474976710656 ∧ (b : Int) < 281474976710656 := by omega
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

theorem unset_ne {u : Option (Slice UInt32)} (h : unset u) : u ≠ none := by obtain ⟨_, rfl, _⟩ := h; simp
theorem sized_mix {t t' : Option (Slice UInt16)} {u u' : Option (Slice UInt32)} (h : sized t u) (h' : sized t' u') : sized t u' := ⟨h.1, h.2.1, h'.2.2⟩
theorem small_len {src : Slice UInt8} (h : (262144 : Int64) ≤ src.len) : 262144 ≤ (src.data.size : Int) := by
  have := le64.1 h; rw [len64] at this; exact this
theorem compressBlockCore.correct : compressBlockCore.spec := by
  intro dst src table inUse
  vcgen [compressBlockCore]
  tidy
  all_goals (try simp only [Option.getD_none, Option.getD_some] at *)
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
  all_goals (try with_reducible exact (‹_ → _› : _ → _) ‹_›)
  all_goals (try (have z := ⟪14 < ((Slice.data (α := UInt8) _).size : Int)⟫; have z' := (shorts ⟪((Slice.data (α := UInt8) _).size : Int) + (Slice.data (α := UInt8) _).size < 281474976710624⟫).2))
  all_goals (try have d0 := pos64 ⟪(0 : Int64) ≤ _⟫)
  all_goals (try (have H := (⟪0 ≤ Int64.toInt _ → holds _ _ _ _ _ _ _ ∧ _⟫) (pos64 ⟪_⟫); have d0 := H.1.2.di0))
  all_goals (try have N := next_stop z z' H.1.2.si0 ⟪_ < Slice.len _ - 14⟫)
  all_goals (try (
    first | have C := ⟪chunked _ _ _ _ _ _ _ _ (min _ _) _ _ _⟫ | have C := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫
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
  all_goals (try (omega; done))
  all_goals (try (rw [K.1]; assumption; done))
  all_goals (try (exact K.2.1; done))
  all_goals (try (exact K.2.2.1; done))
  all_goals (try (exact K.2.2.2.trans ⟪_ ↔ _⟫; done))
  all_goals (try (exact chunk_short C ⟪_⟫; done))
  all_goals (try (have := chunk_holds C ⟪_⟫; exact ⟨this.1, this.2.2⟩; done))
  all_goals (try (have L := small_len ⟪(262144 : Int64) ≤ _⟫))
  all_goals (try (
    have C := ⟪chunked _ _ _ _ _ _ _ _ _ _ _ _⟫
    have K := chunk_keeps C ⟪sized _ _⟫
    obtain ⟨K1, K2, K3, K4⟩ := K
    subst K2))
  all_goals (try (exact holds_start ⟪_⟫ (.inl ⟪unset _⟫); done))
  all_goals (try (exact ⟨holds_start ⟪_⟫ (.inl ⟪unset _⟫), by rw [zero64]; omega⟩; done))
  all_goals (try (decide; done))
  all_goals (try (rw [show (2048 : Int64).toInt = 2048 from rfl]; omega; done))
  all_goals (try (exfalso; exact absurd ⟪Int64.toInt 0 < 0⟫ (by decide)))
  all_goals (try have U := unset_ne ⟪unset _⟫)
  all_goals (try (exact K3.1; done))
  all_goals (try (exact ⟨by simp, (show r_1.data.size = _ from ‹_›).trans K3.2.1, fun _ h => by cases h⟩; done))
  all_goals (try (
    have z : r_1.data.size = 65536 := by rw [show r_1.data.size = _ from ‹_›]; exact K3.2.1
    refine ⟨holds_start ⟨by simp, z, fun _ h => by cases h⟩ (.inr fun i hi => ?_), by rw [zero64]; omega⟩
    have := (⟪∀ k : Nat, k < _ → (Slice.data (α := UInt16) _)[k]! = 0⟫) i (by have := K3.2.1; simp only [Option.getD_some'] at this; omega)
    exact this
    done))
  all_goals (try (rw [zero64]; omega; done))
  all_goals (try (omega; done))
  all_goals (try (exact sized_mix ⟪sized _ _⟫ K3; done))
  all_goals (try (exact fun e => U (K4.1 e); done))
  all_goals (try (exact fun e => U (K4.1 (⟪_ = none ↔ _ = none⟫.1 e)); done))
  all_goals (try (exact fun e => U (⟪_ = none ↔ _ = none⟫.1 e); done))
go_spec compressBlockCore.correct

/-! ### `CompressBlock` -/
section
variable {t : Option (Slice UInt16)} {u : Option (Slice UInt32)}
theorem ready_of (S : sized t u) (h : ¬ u = none) {dict : Slice UInt8} {dd : Option dictData} :
    ready (some { table := t.getD default, inUse := u.getD default, dict := dict, dictData := dd }) := by
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 h
  exact ⟨by simp, S.2.1, S.2.2 w rfl⟩
theorem sized_of {c : Compressor} (h : ready (some c)) : sized (some c.table) (some c.inUse) :=
  ⟨by simp, h.2.1, fun u e => by cases e; exact h.2.2⟩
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
  all_goals (have Z := shorts ⟪((Slice.data (α := UInt8) _).size : Int) + (Slice.data (α := UInt8) _).size < 281474976710624⟫; have z' := Z.1; have z := Z.2)
  all_goals (try with_reducible assumption)
  all_goals (try with_reducible rfl)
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
    first
      | exact ready_of ⟪sized _ _⟫ ⟪¬ _ = none⟫
      | (repeat cases ⟪some _ = some _⟫); exact ⟪keepsDict _ _⟫))
  all_goals (try exact (⟨rfl, rfl⟩ : keepsDict c c))
  all_goals (try with_reducible first | exact zero64 | exact Int.le_of_eq zero64.symm)
  -- What dst holds at each point.
  all_goals (first
    | (have V := (⟪0 ≤ Int64.toInt _ → valid _ _ _ _⟫) (nonneg ⟪¬ _ < (0 : Int64)⟫); have N := nonneg ⟪¬ _ < (0 : Int64)⟫)
    | (have V : valid dst src 0 0 := valid_zero; have N : 0 ≤ (0 : Int64).toInt := by decide)
    | skip)
  all_goals (try have R := ⟪run _ _ _ _ _⟫)
  all_goals (try have R0 := R.1)
  all_goals (first
    | (have H := heads_run R (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; have P := succ_pos R.1 ⟪_⟫ (by omega))
    | (have H := heads_small V N ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; have P := succ_pos N ⟪_⟫ (by omega))
    | skip)
  all_goals (try have O := heads_bounds H ⟪_⟫ (by omega))
  all_goals (try have B := block_end H ⟪_⟫ (by omega) P ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
  all_goals (try exact B.1)
  all_goals (try short_cases)
  all_goals (try omega)
  all_goals (try with_reducible exact room ⟪_⟫)
  all_goals (try with_reducible exact run_next R ⟪_⟫ ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫)
  all_goals (try exact run_first V N ⟪_⟫ ⟪_⟫ ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫)
  all_goals (try (have F := fits H ⟪_⟫ (by omega) ⟪_⟫; have O4 := O.2.2.2.1; omega))
  all_goals (try (have := lt64.1 ⟪di < _⟫; rwa [len64] at this; done))
  all_goals (try (exact left_down ⟪(255 : Int64) ≤ _⟫; done))
go_spec Compressor.CompressBlock.correct
end internal.lz4block

#print axioms internal.lz4block.UncompressBlock.correct
#print axioms internal.lz4block.Compressor.CompressBlock.correct
