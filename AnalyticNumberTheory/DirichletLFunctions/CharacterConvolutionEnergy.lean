import AnalyticNumberTheory.AnalyticTools.CyclicConvolution
import AnalyticNumberTheory.DirichletLFunctions.CharacterPrefixSpectrum
import AnalyticNumberTheory.DirichletLFunctions.PeriodicFourierEnergy

/-! # Mean-square contraction under primitive character convolution

The finite Fourier coefficients of a primitive character have magnitude
at most √q. Parseval before and after convolution converts this bound
into an upper bound q for the squared operator norm on residue arrays.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The squared modulus of each finite Fourier coefficient of a primitive character is at most its modulus q. -/
theorem sq_norm_dft_character_le_level (hχ : χ.IsPrimitive) (k : ZMod q) :
    ‖ZMod.dft (fun a => χ a) k‖^2 ≤ (q : ℝ) := by
  rw [dft_character_eq_gaussSum, norm_gaussSum_of_isPrimitive hχ]
  split
  · exact (Real.sq_sqrt (Nat.cast_nonneg q)).le
  · simp

/-- The energy surviving primitive character convolution is the Fourier energy on the unit frequencies. -/
theorem sum_sq_norm_characterConvolution_eq_units (hχ : χ.IsPrimitive) (G : ZMod q → ℂ) :
    (∑ a, ‖cyclicConvolution (fun b => χ b) G a‖^2) =
      ∑ k : ZMod q, if IsUnit k then ‖ZMod.dft G k‖^2 else 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℝ) ≠ 0)
  rw [← periodic_dft_parseval, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [dft_cyclicConvolution, norm_mul, mul_pow, dft_character_eq_gaussSum, norm_gaussSum_of_isPrimitive hχ]
  by_cases hk : IsUnit k
  · simp [hk, Real.sq_sqrt (Nat.cast_nonneg q)]
  · simp [hk]

/-- Convolution with a primitive character multiplies the squared ℓ² norm of a residue array by at most q. -/
theorem sum_sq_norm_characterConvolution_le (hχ : χ.IsPrimitive) (G : ZMod q → ℂ) :
    (∑ a, ‖cyclicConvolution (fun b => χ b) G a‖^2) ≤ (q : ℝ)*∑ a, ‖G a‖^2 := by
  rw [sum_sq_norm_characterConvolution_eq_units hχ, ← periodic_dft_parseval G]
  refine sum_le_sum fun k _ => ?_
  split <;> first | exact le_rfl | exact sq_nonneg _

/-- At prime level a zero-mean input has its squared norm multiplied by exactly q. -/
theorem sum_sq_norm_characterConvolution_of_prime [Fact q.Prime] (hχ : χ.IsPrimitive) (G : ZMod q → ℂ)
    (hz : ∑ a, G a = 0) :
    (∑ a, ‖cyclicConvolution (fun b => χ b) G a‖^2) = (q : ℝ)*∑ a, ‖G a‖^2 := by
  rw [sum_sq_norm_characterConvolution_eq_units hχ, ← periodic_dft_parseval G]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst k
    simp [ZMod.dft_apply, hz]
  · rw [ite_eq_left (isUnit_iff_ne_zero.mpr hk)]

end AnalyticNumberTheory.DirichletLFunctions
