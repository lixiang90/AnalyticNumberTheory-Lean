import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliFourier
import AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourier
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonCells

/-! # The periodic quadratic Bernoulli function as a sum over all integer frequencies -/

noncomputable section
open Complex MeasureTheory Set
open scoped Real FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The inverse squared Fourier multiplier at the integer frequency k,
defined to be zero at k = 0. -/
def inverseSquareMultiplier (k : ℤ) : ℂ := 1 / fourierMultiplier k ^ 2

@[simp] theorem inverseSquareMultiplier_zero : inverseSquareMultiplier 0 = 0 := by
  simp [inverseSquareMultiplier,fourierMultiplier]

private theorem inverseSquareMultiplier_eq (k : ℤ) :
    inverseSquareMultiplier k = 1 / (2 * π * I) ^ 2 * (1 / (k:ℂ) ^ 2) := by
  rw [inverseSquareMultiplier,fourierMultiplier,ofReal_intCast,mul_pow,one_div,
    mul_inv,one_div,one_div]

/-- Absolute summability of the discrete inverse squared multiplier. -/
theorem summable_inverseSquareMultiplier : Summable inverseSquareMultiplier := by
  have h : Summable (fun n : ℤ => 1 / (n:ℂ)^2) := by
    apply Summable.of_norm
    have hs := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
    simpa only [one_div,norm_inv,norm_pow,norm_intCast,abs_inv,abs_pow] using hs.abs
  simp_rw [funext inverseSquareMultiplier_eq]
  exact h.mul_left _

private theorem fourier_fract_neg_eq_wave (k : ℤ) (x : ℝ) :
    fourier k ((Int.fract (-x) : ℝ) : AddCircle (1:ℝ)) = fourierWave k x := by
  rw [fourier_coe_apply,ofReal_one,div_one,fourierWave_eq]
  have h := fourierPhase_int_translate (Int.fract (-x)) ⌊-x⌋ (-k)
  rw [Int.fract_add_floor] at h
  convert h.symm using 2 <;> push_cast <;> ring

/-- The Fourier series of the negative quadratic kernel with the same sign
and normalization as the Fourier integral used in Poisson summation. -/
theorem hasSum_inverseSquareMultiplier_wave (x : ℝ) :
    HasSum (fun k : ℤ => inverseSquareMultiplier k * fourierWave k x)
      (-(bernoulliKernel 2 x : ℂ)) := by
  have H := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl
    (show Int.fract (-x) ∈ Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have h := H.mul_left (1 / (2 * π * I)^2)
  simp_rw [fourier_fract_neg_eq_wave, ← mul_assoc, ← inverseSquareMultiplier_eq] at h
  convert h using 1
  rw [← bernoulliKernel_even_neg (m := 1) le_rfl x, bernoulliKernel, periodicBernoulli]
  push_cast
  field_simp [Real.pi_ne_zero,I_ne_zero]

end AnalyticNumberTheory.AnalyticTools.Summation
