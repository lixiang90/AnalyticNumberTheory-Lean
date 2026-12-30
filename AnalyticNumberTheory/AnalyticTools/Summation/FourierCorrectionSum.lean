import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliFourierWeights

/-! # Fourier coefficients of the second Euler correction -/

noncomputable section
open MeasureTheory Complex
open scoped FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Integrating the absolutely convergent series of the quadratic kernel
against h gives an absolutely convergent sum of weighted Fourier samples. -/
theorem hasSum_inverseSquareMultiplier_fourier {h : ℝ → ℂ} (hi : Integrable h) :
    HasSum (fun k : ℤ => inverseSquareMultiplier k * 𝓕 h k)
      (-(∫ t, (bernoulliKernel 2 t:ℂ) * h t)) := by
  let F := fun (k : ℤ) (t : ℝ) => inverseSquareMultiplier k * (fourierWave k t * h t)
  have hF (k : ℤ) : Integrable (F k) :=
    (integrable_fourierWave_mul hi k).const_mul _
  have hs : Summable (fun k : ℤ => ∫ t, ‖F k t‖) := by
    simp only [F,norm_mul,norm_fourierWave,one_mul,integral_const_mul]
    exact summable_inverseSquareMultiplier.norm.mul_right _
  have hsum (t : ℝ) : (∑' k : ℤ, F k t) = -((bernoulliKernel 2 t:ℂ) * h t) := by
    dsimp only [F]
    simp_rw [← mul_assoc,tsum_mul_right,(hasSum_inverseSquareMultiplier_wave t).tsum_eq,neg_mul]
  have he (k : ℤ) : (∫ t, F k t) = inverseSquareMultiplier k * 𝓕 h k := by
    unfold F
    rw [integral_const_mul,integral_fourierWave_mul]
  have H := hasSum_integral_of_summable_integral_norm hF hs
  simp_rw [hsum, integral_neg, he] at H
  exact H

/-- The zero sample contributes the supplied mass. The remaining terms
are controlled absolutely by the L¹ norm of the second derivative. -/
theorem hasSum_secondDerivativeTransform (mass : ℂ) {h : ℝ → ℂ} (hi : Integrable h) :
    HasSum (fun k : ℤ => secondDerivativeTransform mass h k)
      (mass - ∫ t, (bernoulliKernel 2 t:ℂ) * h t) := by
  have h₀ : HasSum (fun k : ℤ => if k = 0 then mass else 0) mass := hasSum_ite_eq (0:ℤ) mass
  have hs := h₀.add (hasSum_inverseSquareMultiplier_fourier hi)
  simpa only [secondDerivativeTransform, Int.cast_eq_zero, inverseSquareMultiplier,
    div_eq_mul_inv, one_mul, mul_comm (fourierMultiplier _ ^ 2)⁻¹,sub_eq_add_neg] using hs

end AnalyticNumberTheory.AnalyticTools.Summation
