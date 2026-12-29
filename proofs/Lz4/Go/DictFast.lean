import Lz4.Go.Block
import Lz4.Go.DictBlock
/-! # `Compressor.CompressBlockWithDict` -/
open Go2Lean Std.WP
open Bridge (bytes bytes_len)
namespace internal.lz4block
set_option maxHeartbeats 16000000
set_option experimental.vcgen true
section
variable {v : Compressor} {c : Option Compressor} {src dst dict : Slice UInt8} {n : Int64}
theorem dict_kept (R : readyDict (some v)) (Q : ready c) (K : keepsDict c (some v)) : readyDict c := by
  rw [readyDict] at *; rw [K.1, K.2]; exact R
theorem indexed_with (Q : ready (some v)) (R : readyDict (some v)) (z : ¬ v.dict.len = 0) : indexed (some v) := ⟨Q, R, fun e => z (len_of_size e)⟩
/-- No dictionary in `c` is one that was empty. -/
theorem with_empty (W : window (some v) dict) (z : v.dict.len = 0) (B : block dst src n) : blockWith dst src dict n := by
  have W : bytes v.dict = _ := W
  rw [List.eq_nil_of_length_eq_zero (l := bytes v.dict) (by rw [bytes_len]; exact size_of_len z)] at W
  have L := congrArg List.length W
  rw [List.length_nil, List.length_drop, bytes_len] at L
  have e : bytes dict = [] := List.eq_nil_of_length_eq_zero (by rw [bytes_len]; omega)
  refine ⟨?_, B.2⟩
  rw [e]; exact B.1
theorem with_window (W : window (some v) dict) (K : keepsDict c (some v)) (B : blockWith dst src (c.getD default).dict n) : blockWith dst src dict n := by
  have W : bytes v.dict = _ := W
  have k : (c.getD default).dict = v.dict := K.1
  obtain ⟨V, n1⟩ := B
  rw [k, W] at V
  have := V.longer ((bytes dict).take (dict.data.size - 65536))
  rw [List.take_append_drop] at this
  exact ⟨this, n1⟩
end
theorem Compressor.zero : ready (some {}) ∧ readyDict (some {}) :=
  ⟨⟨some_ne, zeros_len _, Slice.ofList_replicate_data_size _ _ (by rw [List.length_replicate]; decide)⟩, Nat.zero_le _, fun _ => rfl, nofun⟩
theorem Compressor.CompressBlockWithDict.correct : Compressor.CompressBlockWithDict.spec := by
  intro c src dst dict
  vcgen [Compressor.CompressBlockWithDict]
  all_goals clear_lets
  all_goals (try cases ⟪_ = some _⟫)
  all_goals (try simp only [same] at *)
  all_goals go_split_ands
  all_goals (try cases ⟪(_ : Slice UInt8) = _⟫)
  all_goals with_reducible first
    | assumption
    | rfl
    | exact ready_ne ⟪_⟫
    | exact indexed_with ⟪_⟫ ⟪_⟫ ⟪_⟫
    | exact dict_kept ⟪_⟫ ⟪_⟫ ⟪_⟫
    | exact ⟪¬ _ = none → Int64.toInt _ = 0⟫ ⟪_⟫
    | exact ⟪_ → short _ _⟫ ⟪_⟫
    | exact with_empty ⟪_⟫ ⟪_⟫ (⟪_ ∧ _ → block _ _ _⟫ ⟨⟪_⟫, ⟪_⟫⟩)
    | exact with_window ⟪_⟫ ⟪_⟫ (⟪_ ∧ _ → blockWith _ _ _ _⟫ ⟨⟪_⟫, ⟪_⟫⟩)
go_spec Compressor.CompressBlockWithDict.correct
end internal.lz4block
