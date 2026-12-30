import Lz4.Go.HCUnset
import Go2Lean.Proofs.Bits
/-! # `CompressorHC.CompressBlock`

It keeps its contract if `hcNext16` and `hcNext32` keep theirs. -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option maxHeartbeats 64000000
set_option experimental.vcgen true
theorem recoverBlock.correct : recoverBlock.spec := by
  intro panicking e
  go_verify [recoverBlock]
go_spec recoverBlock.correct
theorem len8_pos : ∀ i < 256, 1 ≤ i → 1 ≤ (Bits.len8tab.data[i]! : UInt8).toNat := by decide +kernel
/-- `bits.Len32(x)` is not 0 if `x` is not. -/
theorem Len32_pos (x : UInt32) : ⦃ 1 ≤ x.toNat ⦄ Bits.Len32 x ⦃ fun n => 1 ≤ n.toInt ∧ n.toInt ≤ 32 ⦄ := by
  vcgen [Bits.Len32]
  all_goals go_norm
  all_goals (try subst_vars)
  all_goals (try simp only [UInt8.toNat_add] at *)
  all_goals (try omega)
  case vc15 => have := len8_pos (x.toNat % 256) (by omega) (by omega); rw [Int.toNat_natCast]; omega
  all_goals (go_table Bits.len8tab_le; omega)
theorem depths_pos : ∀ i < 9, 1 ≤ (hcDepths.data[i]!).toInt := by decide +kernel
theorem depth_ix {a : Int64} (h : 1 ≤ a.toInt ∧ a.toInt ≤ 32) : 0 ≤ (min a 9 - 1).toInt ∧ (min a 9 - 1).toInt < 9 := by
  have c9 : (9 : Int64).toInt = 9 := rfl
  have m : 1 ≤ (min a 9).toInt ∧ (min a 9).toInt ≤ 9 := by
    have l : min a 9 ≤ 9 := Std.min_le_right
    have l := le64.1 l
    rcases Std.min_eq_or (a := a) (b := (9 : Int64)) with e | e <;> rw [e] at l ⊢ <;> omega
  have e : (min a 9 - 1).toInt = (min a 9).toInt - 1 := (sub64 (by rw [i1]; omega) (by rw [i1]; omega)).trans (by rw [i1])
  omega
theorem hcDepth.correct : hcDepth.spec := by
  intro level
  vcgen [hcDepth, -Bits.Len32.correct, Len32_pos]
  all_goals go_auto
  case vc3 => exact depths_pos 8 (by decide)
  all_goals have I := depth_ix ⟪_ ∧ _⟫
  case vc6 => exact I.1
  case vc7 => exact I.2
  case vc8 => exact depths_pos _ (by omega)
go_spec hcDepth.correct
/-- After a panic, `err` is not nil. -/
theorem panicked {r : Option (Option Go2Lean.Err)} {P : Prop} (h : ¬ r = none ∧ (r.getD default = none ↔ P ∧ ¬ true = true)) (e : r.getD default = none) : False := (h.2.1 e).2 rfl
theorem short_lost {β : Type} {place : String} {args : β} {d d' s : Slice UInt8} {dl : Int64} (h : shortFor d s dl) (e : (d'.data.size : Int) = d.data.size) :
    shortFor (Slice.lost place args d') s dl := by
  have h : d.data.size < Lz4.Enc.bound (s.data.size - dl.toInt.toNat) := h
  show (Slice.lost place args d').data.size < Lz4.Enc.bound (s.data.size - dl.toInt.toNat); rw [Slice.lost_data_size]; omega
theorem short_out {d s : Slice UInt8} {dl n an : Int64} (v : valid d s dl n an) (n0 : 0 ≤ n.toInt) (h : ¬ (0 ≤ n.toInt ∧ n.toInt < d.data.size)) : shortFor d s dl :=
  short_valid v (le64.2 (by rw [len64]; omega))
theorem short_out_run {d s : Slice UInt8} {dl n an l : Int64} (v : run d s dl n an l) (h : ¬ (0 ≤ n.toInt ∧ n.toInt < d.data.size)) : shortFor d s dl :=
  short_run v (le64.2 (by rw [len64]; have := v.1; omega))
theorem rest_len {s : Slice UInt8} {dl : Int64} (h : 0 ≤ dl.toInt ∧ dl.toInt ≤ s.data.size) : (s.len - dl).toInt = s.data.size - dl.toInt := by
  have := s.len.toInt_lt; rw [len64] at this
  rw [sub64, len64] <;> rw [len64] <;> omega
/-- `start_of` where `t` is not nil. -/
theorem begin_of {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {s : Slice UInt8} {a : Int64} (h : sound (some t) s a) : 0 ≤ t.start.toInt ∧ t.start.toInt ≤ s.data.size := start_of h
theorem keeps_trans {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {a b c : Option (hcTables T)} (h : keepsStart a b) (h' : keepsStart b c) : keepsStart a c := Eq.trans h h'
theorem e02 : ((0 : Int64) = 2) = False := by decide
macro "norm" : tactic => `(tactic| (
  all_goals (try simp only [e02, and_false, false_or, or_false, i0, i1, i2, i3, i14, i64, e12, e21, z32, lt64, le64, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true,
      true_or, or_true, Slice.toInt_len, Slice.size, reduceCtorEq, eq_self, ite_true, ite_false, conv_int32_int64, cast_nat, decide_eq_true_eq, Bool.and_eq_true] at *)))
theorem e10 : ((1 : Int64) = 0) = False := by decide
theorem e01 : ((0 : Int64) = 1) = False := by decide
/-! `vcgen +jp` proves the code after an `if` once, not once for each branch. Its goals then have a disjunction of what the branches did.
These lemmas give what the rest of the proof needs from it, without a goal for each branch. -/
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {t' : Option (hcTables T)} {src dst d d' : Slice UInt8} {i n n' an skip : Int64} {A : Prop}
  {B C : Int64 → Slice hcSeq → Go2Lean.World → Prop}
/-- At `lastLiterals`, on each way there. -/
theorem at_last (g : sound (some t) src t.start) (z : (src.data.size : Int) ≤ 2147483647)
    (h : (skip = 0 ∧ ∃ (t_1 : Option (hcTables T)) (dst_1 : Slice UInt8) (si di anchor credit : Int64) (seqs : Slice hcSeq) (jump start : Int64) (s : Go2Lean.World),
        ((jump = 0 → ((dst_1.data.size : Int) = dst.data.size ∧ keepsStart t_1 (some t)) ∧ ((seqs.data.size : Int) = 64 ∧ si.toInt = anchor.toInt) ∧
              ((written dst_1 src t.start di anchor ∧ sound t_1 src start) ∧ start.toInt ≤ anchor.toInt) ∧ start.toInt ≤ (src.len - 14).toInt) ∧
          (jump = 0 ∨ jump = 1) ∧ (jump = 0 → ¬ si < src.len - 14) ∧
          (jump = 1 → ((((dst_1.data.size : Int) = dst.data.size ∧ written dst_1 src t.start di anchor) ∧ whole t_1) ∧ keepsStart t_1 (some t)) ∧ swept t_1 src)) ∧
        (jump = 1 ∧ t' = t_1 ∧ d = dst_1 ∧ i = si ∧ n = di ∧ an = anchor ∧ B credit seqs s ∨
          ¬ jump = 1 ∧ t' = t_1 ∧ d = dst_1 ∧ i = si ∧ n = di ∧ an = anchor ∧ C credit seqs s)) ∨
      ¬ skip = 0 ∧ t' = some t ∧ d = dst ∧ i = t.start ∧ A) (a : A → n = 0 ∧ an = t.start) :
    (d.data.size : Int) = dst.data.size ∧ written d src t.start n an ∧ whole t' ∧ keepsStart t' (some t) ∧ swept t' src := by
  rcases h with ⟨_, t_1, dst_1, si, di, anchor, credit, seqs, jump, start, s, ⟨h0, j, _, h1⟩, e⟩ | ⟨_, rfl, rfl, _, h⟩
  · have ⟨e1, e2, e3, e4⟩ : t' = t_1 ∧ d = dst_1 ∧ n = di ∧ an = anchor := by
      rcases e with ⟨_, a, b, _, c, d, _⟩ | ⟨_, a, b, _, c, d, _⟩ <;> exact ⟨a, b, c, d⟩
    subst e1 e2 e3 e4
    rcases j with j | j
    · have ⟨⟨a, k⟩, _, ⟨⟨b, c⟩, _⟩, l⟩ := h0 j
      have S := sn_len (Int.lt_of_le_of_lt z (by decide))
      exact ⟨a, b, sound_whole c, k, sound_swept c (.inr (by omega))⟩
    · have ⟨⟨⟨⟨a, b⟩, c⟩, k⟩, l⟩ := h1 j; exact ⟨a, b, c, k, l⟩
  · obtain ⟨rfl, rfl⟩ := a h; exact ⟨rfl, written0 (start_of g), sound_whole g, rfl, sound_swept g (.inl rfl)⟩
/-- After the length of the last literals, on each way there. -/
theorem at_heads {D : Int64 → Go2Lean.World → Prop} {X : Slice UInt8 → Prop} {Y : Prop} {dl : Int64} (v : valid d src dl n an) (n0 : 0 ≤ n.toInt) (z : (src.data.size : Int) ≤ 2147483647) (z' : (dst.data.size : Int) < 281474976710656)
    (e : (d.data.size : Int) = dst.data.size)
    (h : (src.len - an < 15 ∧ (0 ≤ n.toInt ∧ n.toInt < d.data.size) ∧
          ∃ x : Slice UInt8, (x.data.size = d.data.size ∧ ∀ k : Nat, x.data[k]! = if k = n.toInt.toNat then conv ((src.len - an) <<< 4) else d.data[k]!) ∧ d' = x ∧ n' = n ∧ A) ∨
        ¬ src.len - an < 15 ∧ (0 ≤ n.toInt ∧ n.toInt < d.data.size) ∧
          ∃ x : Slice UInt8, X x ∧ ∃ (dst_1 : Slice UInt8) (di lLen : Int64) (s : Go2Lean.World), (((dst_1.data.size : Int) = dst.data.size ∧ Y) ∧ run dst_1 src dl di an lLen ∧ ¬ 255 ≤ lLen) ∧
            (0 ≤ di.toInt ∧ di.toInt < dst_1.data.size) ∧
            ∃ x : Slice UInt8, (x.data.size = dst_1.data.size ∧ ∀ k : Nat, x.data[k]! = if k = di.toInt.toNat then conv lLen else dst_1.data[k]!) ∧ d' = x ∧ n' = di ∧ D lLen s) :
    heads d' src dl (n' + 1) an ∧ 0 < (n' + 1).toInt ∧ (d'.data.size : Int) = dst.data.size := by
  rcases h with ⟨l, ⟨_, b⟩, x, ⟨a, c⟩, rfl, rfl, _⟩ | ⟨_, _, _, _, dst_1, di, lLen, _, ⟨⟨a, _⟩, r, l⟩, ⟨_, b⟩, x, ⟨a', c⟩, rfl, rfl, _⟩
  · exact ⟨heads_small v n0 (by omega) (by omega) l (room' b) c a, succ_pos n0 (room' b) (by omega), by omega⟩
  · exact ⟨heads_run r (by omega) (fun c => l c.1) (room' b) c a', succ_pos r.1 (room' b) (by omega), by omega⟩
end
theorem compressBlockHC.correct : compressBlockHC.spec := by
  intro T _ _ _ _ t src dst level
  vcgen +jp [compressBlockHC, -Slice.set_spec, Slice.set_panics]
  each
    all_goals go_zeta
    all_goals (try with_reducible assumption)
    all_goals (try dsimp only at *)
    all_goals (try (exfalso; exact panicked ⟪¬ _ = none ∧ (_ ↔ _ ∧ ¬ true = true)⟫ ⟪Option.getD _ default = none⟫))
    all_goals (try (exfalso; exact panicked ⟪¬ _ = none ∧ (_ ↔ _ ∧ ¬ true = true)⟫ (⟪Option.getD _ default = none ∧ _⟫).1))
    all_goals (try simp only [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and, ev_to, ev_below,
        same, Option.some.injEq, reduceCtorEq, eq_self, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true, true_and, and_true,
        Option.getD_some, Slice.lost_data_size, decide_eq_true_eq, Bool.and_eq_true, cast_nat] at *)
    all_goals split_ands
    all_goals (try (have E := ⟪¬ Option.getD _ default = none ∨ _⟫; rcases E with E | E))
    all_goals (try have E := ⟪¬ Option.getD _ default = none⟫)
    all_goals (try (exfalso; have h := ⟪Option.getD _ default = none ↔ _⟫; exact E (h.2 rfl)))
    all_goals (try subst_vars)
    all_goals (try simp only [eq_self, Option.getD_some, e10, e01, false_implies, true_implies, true_and, and_true] at *)
    all_goals split_ands
    all_goals (try (have K := begin_of ⟪sound (some _) _ (hcTables.start _)⟫; have SL := rest_len K))
    all_goals (try have L := at_last ⟪sound (some _) _ (hcTables.start _)⟫ ⟪_⟫ ⟪_⟫ (by first | exact fun h => ⟨h.1, h.2.1⟩ | exact fun h => ⟨rfl, h.1⟩))
    all_goals split_ands
    all_goals (try with_reducible assumption)
    all_goals (try exact (⟪whole _⟫).1)
    all_goals (try exact whole_lost ⟪sound _ _ _⟫ (Slice.lost_data_size ..) (Slice.lost_data_size ..))
    all_goals (try (exfalso; exact absurd ⟪0 < Int64.toInt 0⟫ (by decide)))
    -- The last literals.
    all_goals (try have z := ⟪((Slice.data (α := UInt8) _).size : Int) ≤ 2147483647⟫)
    all_goals (first
      | (have W := ⟪written _ _ _ _ _⟫; have V := W.2; have N := W.1)
      | (have V := valid_start (d := dst) (begin_of ⟪sound (some _) _ (hcTables.start _)⟫).1 (begin_of ⟪sound (some _) _ (hcTables.start _)⟫).2; have N : 0 ≤ (0 : Int64).toInt := by decide)
      | skip)
    all_goals (try (have H := at_heads V N ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; have P := H.2.1; have e := H.2.2; have H := H.1))
    all_goals (try have R := ⟪run _ _ _ _ _ _⟫)
    all_goals (try have O := heads_bounds H (by omega) (by omega))
    all_goals (try have B := block_copy H (Int.lt_of_le_of_lt z (by decide)) (by omega) ⟪¬ _ < _⟫ P (.inr rfl) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
    all_goals (try with_reducible first
      | exact short_lost (tight_short ⟪written _ _ _ _ _⟫ ⟪tight _ _ _ _⟫) (by omega)
      | exact short_lost (short_out_run R ⟪¬ (_ ∧ _)⟫) (by omega)
      | exact short_lost (short_out V N ⟪¬ (_ ∧ _)⟫) (by omega))
    all_goals (try exact short_heads H (by omega) (by omega) ⟪_ < _⟫)
    all_goals (try exact B.1)
    all_goals (try exact absurd B.2 (Int.not_lt.2 ⟪_⟫))
    all_goals (try (rw [len64]; omega))
    all_goals (try omega)
    all_goals (try with_reducible exact ⟨by omega, run_next R (lt64.2 (by rw [len64]; assumption)) ⟪_⟫ (by omega) ⟪_⟫ ⟪_⟫⟩)
    all_goals (try with_reducible exact ⟨by omega, run_first V N (room' ⟪_⟫) ⟪_⟫ (by omega) (by omega) ⟪_⟫ ⟪_⟫⟩)
    all_goals (try (exact left_down ⟪(255 : Int64) ≤ _⟫; done))
    -- The matches.
    norm
    all_goals split_ands
    all_goals (try (have L := ⟪(_ : Int64) = 1 ∨ (_ : Int64) = 2⟫; rcases L with L | L <;> subst L))
    norm
    all_goals (try (exfalso; exact ⟪¬ Option.getD _ default = none⟫ (⟪Option.getD _ default = none ↔ True⟫.2 trivial)))
    all_goals (try with_reducible exact short_capFor ⟪bounded _ _⟫ ⟪((Slice.data (α := UInt8) dst).size : Int) < _⟫ (by omega) (begin_of ⟪sound (some _) _ (hcTables.start _)⟫))
    all_goals (repeat' with_reducible apply And.intro)
    all_goals split_ands
    all_goals mp_all
    all_goals (try subst_vars)
    all_goals split_ands
    all_goals (try (have A := ⟪added _ _ _ _ _ _ _⟫; have WA := written_added ⟪written _ _ _ _ _⟫ A))
    all_goals (try with_reducible assumption)
    all_goals (try have S := sn_len (Int.lt_of_le_of_lt ⟪((Slice.data (α := UInt8) _).size : Int) ≤ 2147483647⟫ (by decide)))
    all_goals (try omega)
    all_goals (try (have W := two_nums ⟪atSearch2 _ _ _ _ _⟫; have N1 := W.2.1; have W0 := W.1.all; have W1 := W.2.1.all))
    all_goals (try (have W := three_nums ⟪atSearch3 _ _ _ _ _⟫; have W0 := W.1.all; have W1 := W.2.1.all))
    all_goals (try have E := ends_at ⟪Int64.toInt _ = Int32.toInt (hcSeq.pos _) + Int32.toInt (hcSeq.mLen _)⟫ N1)
    all_goals (try (have T := three ⟪atSearch3 _ _ _ _ _⟫ ⟪isAfter _ _ _⟫; have T0 := T.n.all; have T1 := T.a; have T2 := T.gap; have T3 := T.st))
    all_goals (try have E := ends_at ⟪Int64.toInt _ = Int32.toInt (hcSeq.pos _) + Int32.toInt (hcSeq.mLen _)⟫ T.n)
    all_goals (try (have U := T.until ⟪isUntil _ _ _⟫; have NU := U.1; have U0 := U.1.all))
    all_goals (try have En := ends_one ⟪ends (Slice.ofList [_] _) _ _⟫)
    all_goals (try have En := ends_two ⟪ends (Slice.ofList [_, _] _) _ _⟫)
    all_goals (try have V0 := written_an ⟪written _ _ _ _ _⟫)
    all_goals split_ands
    all_goals (try omega)
    all_goals (try with_reducible first
      | exact written0 (begin_of ⟪sound (some _) _ (hcTables.start _)⟫)
      | exact Int.le_refl _
      | exact two_top ⟪found _ _ _ _ _⟫
      | exact todo_one ⟪written _ _ _ _ _⟫ T.n1 T.a _
      | exact todo_one ⟪written _ _ _ _ _⟫ N1 (by omega) _
      | exact todo_one ⟪written _ _ _ _ _⟫ NU (by omega) _
      | exact todo_two ⟪written _ _ _ _ _⟫ NU (by omega) T.n (by omega) _)
    all_goals (try have Z := ⟪((Slice.data (α := UInt8) _).size : Int) ≤ 2147483647⟫)
    all_goals (try have F := ⟪found _ _ (conv _) (conv _) _⟫)
    -- What an `if` before a `goto` left in `m0`, `m1` or `m2`.
    all_goals (try (have C := ⟪_ ∧ _ ∨ _ ∧ (_ : hcSeq) = _⟫; rcases C with ⟨C, e⟩ | ⟨C, e⟩ <;> (try rcases e with ⟨e, C'⟩ | ⟨e, C'⟩) <;> subst_vars))
    all_goals (try first
      | exact T.left Z F ⟪_⟫
      | exact T.on Z F ⟪_⟫ (by omega) (by omega) ⟪_⟫ En
      | (have J := T.right Z F ⟪_⟫ ⟪_⟫ En; (repeat' split at J) <;> first | with_reducible exact J | with_reducible contradiction)
      | (have J := two_step ⟪atSearch2 _ _ _ _ _⟫ Z F (by omega) (by omega)
         (repeat' split at J) <;> first | with_reducible exact J | with_reducible contradiction | exact absurd ⟨⟪_⟫, ⟪_⟫⟩ ⟪¬ (_ ∧ _)⟫))
    all_goals (try with_reducible first
      | exact sound_whole ⟪sound _ _ _⟫
      | exact sound_swept ⟪sound _ _ _⟫ (.inr (by omega))
      | exact sound_swept ⟪sound _ _ _⟫ (.inl rfl)
      | exact keeps_trans ⟪keepsStart _ _⟫ ⟪keepsStart _ _⟫
      | exact short_lost (tight_short ⟪written _ _ _ _ _⟫ ⟪tight _ _ _ _⟫) (by omega))
    all_goals (try (show keepsStart _ _; exact rfl))
    all_goals (try have Q := same_spliced ⟪((Slice.data (α := hcSeq) _).size : Int) = (Slice.data (α := hcSeq) _).size⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫; subst Q)
    all_goals (try first
      | exact todo_list' ⟪written _ _ _ _ _⟫ ⟪finds _ _ _ _ _ _⟫ (by omega) (by omega) ⟪_⟫ ⟪_⟫
      | (have F := ⟪finds _ _ _ _ _ _⟫; exact ends_list' ⟪written _ _ _ _ _⟫ F (by omega) (by omega) (by omega) ⟪_⟫ ⟪_⟫ ⟪_⟫ ⟪_⟫)
      | (simp [Slice.ofList]; done)
      | exact ⟪sound _ _ _⟫.1
      | exact (⟪wide _ _⟫ : HcGo.Fits _ _)
      | with_reducible rfl
      -- `have` fails at once where there is no `R`. Without it, Lean takes 50 s to see that `run_next` does not fit.
      | (have R := R; exact run_next R (lt64.2 (by rw [len64]; assumption)) (le64.2 ⟪_⟫) (by omega) ⟪_⟫ ⟪_⟫)
      | exact run_first V N (room' ⟪_⟫) (mt lt64.1 ⟪_⟫) (by omega) (by omega) ⟪_⟫ ⟪_⟫)
go_spec compressBlockHC.correct
/-! ### `CompressorHC.CompressBlock` -/
open Bridge (bytes bytes_len)
open HcGo (entry tabs)
theorem fits_i32 {n : Nat} (h : n ≤ 2147483647) : HcGo.Fits Int32 n := by
  refine ⟨fun p hp => ?_, fun x => ⟨x.le_toInt, x.toInt_lt⟩⟩
  show (Int32.ofInt p).toInt = p
  rw [Int32.toInt_ofInt]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem fits_u16 {n : Nat} (h : n ≤ 65536) : HcGo.Fits UInt16 n := by
  refine ⟨fun p hp => ?_, fun x => ?_⟩
  · show ((UInt16.ofInt p).toNat : Int) = p
    have e : (UInt16.ofInt p).toNat = ((p : Int) % 65536).toNat := by simp [UInt16.ofInt, UInt16.toNat_ofNat']; omega
    rw [e]; omega
  · show -2147483648 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < 2147483648
    have := x.toNat_lt; omega
section
variable {T : Type} [Inhabited T] [DecidableEq T] [GoInteger T] {t : hcTables T} {h : Slice T} {src : Slice UInt8}
/-- Tables that hold no position, whatever is in `chainTable`. -/
theorem sound_zero (a : t.hashTable.data.size = 65536) (b : t.chainTable.data.size = 65536) (s : t.start = 0) (z : ∀ h : Nat, h < 65536 → entry t.hashTable.data[h]! = 0) :
    sound (some t) src t.start := by
  rw [s]; exact ⟨by simp, by dsimp only [Option.getD_some]; rw [s]; exact ⟨Int.le_refl _, Int.natCast_nonneg _⟩, a, b, Int.le_refl _, fun _ h hh => .inl (z h hh), fun _ => False, fun _ h => h.elim, fun h hh => .inl (z h hh), fun _ h => h.elim⟩
omit [DecidableEq T] in
theorem zeros_entry {x : T} (e : entry x = 0) (i : Nat) (h : i < 65536) : entry (Slice.ofList (List.replicate 65536 x)).data[i]! = 0 := by
  rw [Slice.ofList_replicate_getElem!, ite_eq_left h]; exact e
theorem empty_usable {t : Option (hcTables T)} (E : empty t) : usable t := ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, nofun⟩
theorem sound_empty {t : Option (hcTables T)} (E : empty t) : sound t src (t.getD default).start := by
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 E.1
  exact sound_zero E.2.1 E.2.2.1 (Int64.toInt_inj.1 E.2.2.2.1) (E.2.2.2.2 rfl)
/-- Without a dictionary, `compressBlockHC` promises what its callers do. -/
theorem usable_of {t t' : Option (hcTables T)} (w : whole t') (k : keepsStart t' t) (z : (t.getD default).start.toInt = 0) : usable t' :=
  ⟨w.1, w.2.1, w.2.2, (congrArg Int64.toInt k).trans z, nofun⟩
theorem placed_of {t t' : Option (hcTables T)} (w : swept t' src) (k : keepsStart t' t) (z : (t.getD default).start.toInt = 0) : placed t' src 0 :=
  w ((congrArg Int64.toInt k).trans z)
end
section
variable {d s : Slice UInt8} {dl n : Int64}
theorem short_of (h : shortFor d s dl) (z : dl.toInt = 0) : short d s := by
  have h : d.data.size < Lz4.Enc.bound (s.data.size - dl.toInt.toNat) := h
  rw [z] at h; exact h
theorem block_of (h : blockFor d s dl n) (z : dl.toInt = 0) : block d s n := by
  have h : Lz4.Enc.Valid ((Bridge.bytes s).take dl.toInt.toNat) ((Bridge.bytes s).drop dl.toInt.toNat) _ ∧ _ := h
  rw [z] at h; exact h
end
theorem zeros_len {T : Type} [Inhabited T] (x : T) : (Slice.ofList (List.replicate 65536 x)).data.size = 65536 := Slice.ofList_replicate_data_size _ _ _
section
variable {v : CompressorHC} {t : Option (hcTables UInt16)} {l : Option (hcTables Int32)} {b : Bool} {src : Slice UInt8}
theorem empty_small_zero (R : readyHC (some v)) : empty (some { v.small with hashTable := Slice.ofList (List.replicate 65536 0) }) :=
  ⟨Option.some_ne_none _, zeros_len _, R.2.1.2.1, R.2.1.2.2.1, fun _ => zeros_entry rfl⟩
theorem empty_small (R : readyHC (some v)) (c : ¬ v.smallDirty = true) : empty (some v.small) :=
  ⟨Option.some_ne_none _, R.2.1.1, R.2.1.2.1, R.2.1.2.2.1, fun _ => R.2.1.2.2.2 (by simpa using c)⟩
theorem ready_small (R : readyHC (some v)) (u : usable t) : readyHC (some { v with small := t.getD default, smallDirty := true }) :=
  ⟨Option.some_ne_none _, ⟨u.2.1, u.2.2.1, u.2.2.2.1, nofun⟩, R.2.2⟩
theorem ready_short {e : Option Go2Lean.Err} (R : readyHC (some v)) (u : usable t) (z : e = none → empty t) :
    readyHC (some { v with small := t.getD default, smallDirty := e.isSome }) :=
  ⟨Option.some_ne_none _, ⟨u.2.1, u.2.2.1, u.2.2.2.1, fun d => (z (by simpa using d)).2.2.2.2 rfl⟩, R.2.2⟩
theorem ready_large (R : readyHC (some v)) (u : usable l) : readyHC (some { v with large := l, largeDirty := true }) :=
  ⟨Option.some_ne_none _, R.2.1, fun t e => by have e : l = some t := e; subst e; exact ⟨u.2.1, u.2.2.1, rfl, nofun⟩⟩
theorem sound_large {t : hcTables Int32} (R : readyHC (some v)) (e : v.large = some t) (c : ¬ v.largeDirty = true) : sound (some { t with start := 0 }) src 0 :=
  have ⟨a, b, _, z⟩ := R.2.2 t e
  sound_zero a b rfl (z (by simpa using c))
theorem sound_large_zero {t : hcTables Int32} (R : readyHC (some v)) (e : v.large = some t) :
    sound (some { t with hashTable := Slice.ofList (List.replicate 65536 0), start := 0 }) src 0 :=
  sound_zero (zeros_len _) (R.2.2 t e).2.1 rfl (zeros_entry rfl)
theorem sound_new : sound (some ({} : hcTables Int32)) src 0 :=
  sound_zero (zeros_len _) (zeros_len _) rfl (zeros_entry rfl)
end
/-- What `append` gives, starting from an empty slice, is the slice that it adds. -/
theorem append_empty {e s r : Slice UInt8} (h : (e.data.size : Int) = 0) (l : r.data.size = e.data.size + s.data.size)
    (a : ∀ k : Nat, r.data[k]! = if k < e.data.size then e.data[k]! else s.data[k - e.data.size]!) : r = s := by
  have e0 : e.data.size = 0 := by omega
  obtain ⟨r, _⟩ := r; obtain ⟨s, _⟩ := s
  congr 1
  refine Array.ext (by simpa [e0] using l) fun i h1 h2 => ?_
  have := a i
  simpa [e0, getElem!_pos, h1, h2] using this
theorem i768 : (768 : Int64).toInt = 768 := rfl
theorem i65536 : (65536 : Int64).toInt = 65536 := rfl
theorem i2147483647 : (2147483647 : Int64).toInt = 2147483647 := rfl
theorem hcTables.compressShort.correct : hcTables.compressShort.spec := by
  intro T _ _ _ _ t src dst level
  vcgen [hcTables.compressShort]
  all_goals go_zeta
  tidy
  all_goals (try dsimp only at *)
  all_goals (try simp only [eq_self, true_and, true_implies, i0, i768] at *)
  -- The copy is src.
  all_goals (try (have Q := append_empty ⟪((Slice.data (α := UInt8) _).size : Int) = 0⟫ ⟪_⟫ ⟪∀ k : Nat, _ = ite _ _ _⟫; subst Q))
  all_goals (try (have E := Option.isNone_iff_eq_none.1 ⟪Option.isNone _ = true⟫; subst E))
  all_goals (try have z0 : (Option.getD t default).start.toInt = 0 := (⟪empty t⟫).2.2.2.1)
  all_goals (try exact usable_of ⟪whole _⟫ ⟪keepsStart _ t⟫ z0)
  all_goals (try exact placed_of (⟪none = none → swept _ _⟫ rfl) ⟪keepsStart _ t⟫ z0)
  all_goals (try exact absurd rfl ⟪¬ Option.isNone none = true⟫)
  all_goals (try with_reducible rfl)
  all_goals (try with_reducible assumption)
  all_goals (try omega)
  all_goals (try exact sound_empty ⟪empty _⟫)
  all_goals (try exact (⟪wide _ _⟫ : HcGo.Fits _ _))
  all_goals (try exact empty_usable ⟪empty _⟫)
  all_goals (try exact block_of (⟪_ ∧ _ → blockFor _ _ _ _⟫ ⟪_ ∧ _⟫) z0)
  all_goals (try exact block_of (⟪0 < Int64.toInt _ → blockFor _ _ _ _⟫ (by omega)) z0)
  all_goals (try exact short_of (⟪_ ∨ _ → shortFor _ _ _⟫ ⟪_ ∨ _⟫) z0)
  all_goals (try exact ⟪_ → Int64.toInt _ = 0⟫ ⟪_⟫)
go_spec hcTables.compressShort.correct
theorem CompressorHC.CompressBlock.correct : CompressorHC.CompressBlock.spec := by
  intro c src dst depth
  vcgen [CompressorHC.CompressBlock]
  all_goals go_zeta
  all_goals (try simp only [Option.some.injEq] at *)
  tidy
  all_goals (try dsimp only at *)
  all_goals (try simp only [eq_self, true_and, true_implies, le64, lt64, len64, i0, i768, i65536, i2147483647] at *)
  all_goals have R := ⟪readyHC _⟫
  all_goals (try exact R.1)
  all_goals (try with_reducible assumption)
  all_goals (try (rename _ = none => e; exact nomatch e))
  all_goals (try omega)
  all_goals (try exact ⟪_ → Int64.toInt _ = 0⟫ ⟪_⟫)
  all_goals (try (show keepsDictHC _ _; exact (rfl : _ = _)))
  -- What `compressBlockHC` promises, without a dictionary.
  all_goals (try exact ⟪0 < Int64.toInt _ → block _ _ _⟫ (by omega))
  all_goals (try exact ⟪_ ∨ Int64.toInt _ ≤ 0 → short _ _⟫ (.inr (by omega)))
  all_goals (try exact .inl (⟪¬ _ = none ∨ _ → short _ _⟫ (.inl ⟪_⟫)))
  all_goals (try first
    | exact block_of (⟪0 < Int64.toInt _ → blockFor _ _ _ _⟫ (by omega)) (by exact R.2.1.2.2.1)
    | exact block_of (⟪0 < Int64.toInt _ → blockFor _ _ _ _⟫ (by omega)) (by exact rfl)
    | exact short_of (⟪_ ∨ Int64.toInt _ ≤ 0 → shortFor _ _ _⟫ (.inr (by omega))) (by exact R.2.1.2.2.1)
    | exact short_of (⟪_ ∨ Int64.toInt _ ≤ 0 → shortFor _ _ _⟫ (.inr (by omega))) (by exact rfl)
    | exact .inl (short_of (⟪¬ _ = none ∨ _ → shortFor _ _ _⟫ (.inl ⟪_⟫)) (by exact R.2.1.2.2.1))
    | exact .inl (short_of (⟪¬ _ = none ∨ _ → shortFor _ _ _⟫ (.inl ⟪_⟫)) (by exact rfl)))
  all_goals (try (right; omega))
  all_goals (try first | exact fits_u16 (by omega) | exact fits_i32 (by omega) | exact Option.some_ne_none _)
  all_goals (try first
    | exact fun e => ⟪¬ Option.isNone _ = true⟫ (by rw [e]; rfl)
    | exact sound_empty (empty_small_zero R)
    | exact sound_empty (empty_small R ⟪_⟫)
    | exact empty_small_zero R
    | exact empty_small R ⟪_⟫
    | exact ready_short R ⟪usable _⟫ ⟪_ → empty _⟫
    | exact ready_small R (usable_of ⟪whole _⟫ ⟪keepsStart _ _⟫ (by exact R.2.1.2.2.1))
    | exact ready_large R (usable_of ⟪whole _⟫ ⟪keepsStart _ _⟫ (by exact rfl)))
  all_goals (try cases ⟪some _ = some _⟫)
  · exact sound_new
  · have H := sound_large_zero (src := src) R ⟪CompressorHC.large _ = some _⟫; exact H
  · exact sound_large R ⟪_⟫ ⟪_⟫
go_spec CompressorHC.CompressBlock.correct
end internal.lz4block
