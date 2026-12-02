import AnalyticNumberTheory.AnalyticTools.ResidueSawtoothVariance
import AnalyticNumberTheory.DirichletLFunctions.CenteredCharacterEnergy
import AnalyticNumberTheory.DirichletLFunctions.PrimePowerPrimitivity

/-! # Exact variance of incomplete character sums at prime level

Centering the sawtooth array leaves its convolution with a nonprincipal
character unchanged. The upper bound (q²−1)/12 for the full quadratic
deviation is an exact identity at prime level.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Centering the sawtooth kernel changes no centered character sum because the character has total sum zero. -/
theorem centeredCharacterPrefix_eq_neg_centeredConvolution (hne : χ ≠ 1) (a : ZMod q) :
    cyclicPrefix (fun b => χ b) (a+1)-characterPrefixMean χ =
      -cyclicConvolution (fun b => χ b) centeredResidueSawtooth a := by
  rw [centeredCharacterPrefix_eq_neg_convolution hne]
  simp only [cyclicConvolution, centeredResidueSawtooth_eq_add_const, mul_add, sum_add_distrib,
    ← sum_mul, sum_zmod_eq_zero_of_ne_one hne, zero_mul, add_zero]

private theorem level_mul_sawtooth_energy :
    (q : ℝ)*(∑ a : ZMod q, ‖centeredResidueSawtooth a‖^2) = ((q : ℝ)^2-1)/12 := by
  rw [sum_sq_norm_centeredResidueSawtooth]
  field_simp [(show (q : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne q))]

/-- The full sum of squared deviations about the mean is at most (q²−1)/12 at every primitive level. -/
theorem sum_sq_norm_centeredCharacterPrefix_le_variance (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (∑ a : ZMod q, ‖cyclicPrefix (fun b => χ b) (a+1)-characterPrefixMean χ‖^2) ≤ ((q : ℝ)^2-1)/12 := by
  simp_rw [centeredCharacterPrefix_eq_neg_centeredConvolution hne, norm_neg]
  exact (sum_sq_norm_characterConvolution_le hχ centeredResidueSawtooth).trans_eq level_mul_sawtooth_energy

/-- Every nonprincipal character of prime modulus has exactly (q²−1)/12 total squared deviation. -/
theorem sum_sq_norm_centeredCharacterPrefix_of_prime [Fact q.Prime] (hne : χ ≠ 1) :
    (∑ a : ZMod q, ‖cyclicPrefix (fun b => χ b) (a+1)-characterPrefixMean χ‖^2) = ((q : ℝ)^2-1)/12 := by
  simp_rw [centeredCharacterPrefix_eq_neg_centeredConvolution hne, norm_neg]
  have hχ := (isPrimitive_prime_iff_ne_one Fact.out χ).mpr hne
  exact (sum_sq_norm_characterConvolution_of_prime hχ _ sum_centeredResidueSawtooth).trans level_mul_sawtooth_energy

end AnalyticNumberTheory.DirichletLFunctions
