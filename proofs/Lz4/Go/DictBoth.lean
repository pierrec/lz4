import Lz4.Go.DictFast
import Lz4.Go.HCDict
/-! # `DictCompressor.CompressBlock` -/
open Go2Lean Std.WP
namespace internal.lz4block
set_option maxHeartbeats 1600000
set_option experimental.vcgen true
section
variable {v : DictCompressor} {f : Option Compressor} {h : Option CompressorHC}
theorem both_of (B : readyBoth (some v)) : ready (some v.fast) ∧ readyDict (some v.fast) := ⟨B.2.1, B.2.2.1⟩
theorem both_fast (B : readyBoth (some v)) (R : ready f) (D : readyDict f) : readyBoth (some { fast := f.getD default, hc := v.hc }) := by
  obtain ⟨f, rfl⟩ := Option.ne_none_iff_exists'.1 R.1
  exact ⟨some_ne, R, D, B.2.2.2⟩
theorem both_hc (F : ready (some v.fast)) (D : readyDict (some v.fast)) (R : readyHC h) (E : readyDictHC h) : readyBoth (some { fast := v.fast, hc := h }) :=
  ⟨some_ne, F, D, fun _ e => by cases e; exact ⟨R, E⟩⟩
theorem both_some (B : readyBoth (some v)) (n : ¬ v.hc.isNone = true) : readyHC v.hc ∧ readyDictHC v.hc := by
  obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.1 (fun z => n (by rw [z]; rfl) : v.hc ≠ none)
  rw [e]; exact B.2.2.2 h e
theorem level_num {x : UInt32} (h : ¬ x = 0) : ¬ (x.toNat : Int) = 0 := fun e => h (UInt32.toNat_inj.1 (Int.ofNat.inj e))
end
theorem DictCompressor.zero : readyBoth (some {}) := ⟨some_ne, Compressor.zero.1, Compressor.zero.2, nofun⟩
theorem DictCompressor.CompressBlock.correct : DictCompressor.CompressBlock.spec := by
  intro c src dst dict level
  rcases c with _ | c
  · vcgen [DictCompressor.CompressBlock]; all_goals exact absurd rfl ⟪_ ∧ readyBoth none⟫.2.1
  vcgen [DictCompressor.CompressBlock]
  tidy
  all_goals (repeat cases ⟪some _ = some _⟫)
  all_goals (try dsimp only)
  all_goals have B := ⟪readyBoth (some _)⟫
  all_goals have ⟨B1, B2⟩ := both_of B
  all_goals with_reducible first
    | assumption
    | rfl
    | exact CompressorHC.zero.1
    | exact CompressorHC.zero.2
    | exact (both_some B ⟪_⟫).1
    | exact (both_some B ⟪_⟫).2
    | exact both_fast B ⟪_⟫ ⟪_⟫
    | exact both_hc B1 B2 ⟪_⟫ ⟪_⟫
    | exact ⟪¬ _ = none → Int64.toInt _ = 0⟫ ⟪_⟫
    | exact ⟪_ ∧ _ → blockWith _ _ _ _⟫ ⟨rfl, ⟪_⟫⟩
    | exact ⟪_ ∧ _ → short _ _⟫ ⟨rfl, ⟪_⟫⟩
    | exact ⟪_ ∨ _ → short _ _⟫ (.inr ⟪_⟫)
    | exact .inl (⟪_ ∨ _ → short _ _⟫ (.inl ⟪_⟫))
    | exact (⟪¬ _ = none → short _ _ ∨ _⟫ ⟪_⟫).imp id fun h => ⟨level_num ⟪¬ level = 0⟫, h⟩
    | omega
go_spec DictCompressor.CompressBlock.correct
end internal.lz4block
