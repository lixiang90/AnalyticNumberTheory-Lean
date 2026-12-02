import AnalyticNumberTheory.AnalyticTools.CyclicPrefixSineSeries
import AnalyticNumberTheory.ExponentialSums.RationalMeshDistances

/-! # Truncation on a rational mesh

The translate whose argument is integral contributes zero error.
The remaining reciprocal distances sum to a harmonic factor, giving
a uniform estimate over the mesh points for every bounded residue array.
-/

noncomputable section

open Finset AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

private theorem scalar_sine_error_le_inv {H : ℕ} (hH : 0 < H) (x : ℝ) :
    |midpointSawtooth x + sawtoothSineSum H x| ≤ (6/(H : ℝ))*(distToInt x)⁻¹ := by
  by_cases hd : distToInt x = 0
  · obtain ⟨k, rfl⟩ := (distToInt_eq_zero_iff x).mp hd
    simp only [midpointSawtooth_intCast, sawtoothSineSum_intCast, hd, inv_zero, mul_zero, add_zero, abs_zero, le_refl]
  · have hp : 0 < (H : ℝ)*distToInt x := mul_pos (Nat.cast_pos.mpr hH) ((distToInt_nonneg _).lt_of_ne' hd)
    calc
      _ ≤ 6/(1+(H : ℝ)*distToInt x) := abs_midpointSawtooth_add_sineSum_le H x
      _ ≤ 6/((H : ℝ)*distToInt x) := div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The error has a reciprocal-distance majorant with zero contribution at an integral translate. -/
theorem norm_cyclicPrefixSineApprox_sub_midpoint_le_inv (F : ZMod q → ℂ) (hz : ∑ a, F a = 0)
    {H : ℕ} (hH : 0 < H) (y : ℝ) :
    ‖cyclicPrefixSineApprox F H y-residueStepMidpoint (fun a => cyclicPrefix F (a+1)) y‖ ≤
      (6/(H : ℝ))*∑ a, ‖F a‖*(distToInt (y-(a.val : ℝ)/q))⁻¹ := by
  rw [cyclicPrefixSineApprox_sub_midpoint_eq_sum F hz, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖F a‖*((6/(H : ℝ))*(distToInt (y-(a.val : ℝ)/q))⁻¹) :=
      mul_le_mul_of_nonneg_left (scalar_sine_error_le_inv hH _) (norm_nonneg _)
    _ = _ := by ring

/-- On every mesh point the error is at most 12 B q H_{q−1}/H when all weights have norm at most B. -/
theorem norm_cyclicPrefixSineApprox_sub_midpoint_on_grid_le (F : ZMod q → ℂ) (hz : ∑ a, F a = 0)
    {B : ℝ} (hB : ∀ a, ‖F a‖ ≤ B) {H : ℕ} (hH : 0 < H) (k : ℤ) :
    ‖cyclicPrefixSineApprox F H ((k : ℝ)/q)-residueStepMidpoint (fun a => cyclicPrefix F (a+1)) ((k : ℝ)/q)‖ ≤
      12*B*(q : ℝ)*(harmonic (q-1) : ℝ)/H := by
  have hB0 := (norm_nonneg (F 0)).trans (hB 0)
  calc
    _ ≤ _ := norm_cyclicPrefixSineApprox_sub_midpoint_le_inv F hz hH _
    _ ≤ (6/(H : ℝ))*(B * (2*(q : ℝ)*(harmonic (q-1) : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ ∑ a : ZMod q, B*(distToInt ((k : ℝ)/q-(a.val : ℝ)/q))⁻¹ :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hB a) (inv_nonneg.mpr (distToInt_nonneg _))
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_inv_distToInt_sub_grid_le k) hB0
    _ = _ := by ring

end AnalyticNumberTheory.AnalyticTools
