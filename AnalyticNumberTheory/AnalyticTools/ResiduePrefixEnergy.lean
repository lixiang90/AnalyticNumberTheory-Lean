import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Energy bound for the prefix of a finite residue array

Cauchy–Schwarz bounds a prefix of length r≤q by the square root of r
times the ℓ² norm of the full array.
-/

noncomputable section

open Finset

namespace AnalyticNumberTheory.AnalyticTools

/-- The norm of a prefix of distinct cyclic residues is bounded by √r times the full quadratic norm. -/
theorem norm_sum_residue_prefix_le_sqrt_energy {q : ℕ} [NeZero q] (F : ZMod q → ℂ) {r : ℕ} (hr : r ≤ q) :
    ‖∑ n ∈ range r, F n‖ ≤ Real.sqrt r * Real.sqrt (∑ a : ZMod q, ‖F a‖^2) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hfull : 0 ≤ ∑ a : ZMod q, ‖F a‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ n ∈ range r, ‖F (n : ZMod q)‖)^2 ≤ (r : ℝ) * ∑ a : ZMod q, ‖F a‖^2 := by
    calc
      _ ≤ (r : ℝ) * ∑ n ∈ range r, ‖F (n : ZMod q)‖^2 := by
        simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s := range r) (f := fun n : ℕ => ‖F n‖)
      _ ≤ _ := by
        rw [sum_residues_eq_range]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => sq_nonneg _)) hr0
  apply (norm_sum_le _ _).trans
  have hroot : (Real.sqrt r * Real.sqrt (∑ a : ZMod q, ‖F a‖^2))^2 =
      (r : ℝ)*(∑ a : ZMod q, ‖F a‖^2) := by rw [mul_pow, Real.sq_sqrt hr0, Real.sq_sqrt hfull]
  exact (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp (hs.trans_eq hroot.symm)

end AnalyticNumberTheory.AnalyticTools
