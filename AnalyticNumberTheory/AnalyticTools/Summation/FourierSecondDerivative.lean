import AnalyticNumberTheory.AnalyticTools.Summation.ImproperDerivativeDecay
import Mathlib.Analysis.Fourier.FourierTransform

/-! # Improper Fourier integrals with an absolutely integrable second derivative -/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The multiplier 2πiξ for differentiation under the Fourier transform. -/
def fourierMultiplier (ξ : ℝ) : ℂ := 2 * Real.pi * I * ξ

/-- The Fourier kernel with the negative sign in the exponent. -/
def fourierWave (ξ t : ℝ) : ℂ := Complex.exp (-fourierMultiplier ξ * t)

theorem fourierMultiplier_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) : fourierMultiplier ξ ≠ 0 := by
  simp [fourierMultiplier,Real.pi_ne_zero,hξ]

theorem fourierWave_eq (ξ t : ℝ) :
    fourierWave ξ t = Complex.exp (((-2*Real.pi*(t*ξ):ℝ):ℂ)*I) := by
  unfold fourierWave fourierMultiplier
  congr 1
  push_cast
  ring

@[simp] theorem norm_fourierWave (ξ t : ℝ) : ‖fourierWave ξ t‖ = 1 := by
  rw [fourierWave_eq,Complex.norm_exp_ofReal_mul_I]

/-- Differentiation of the Fourier kernel with respect to its spatial variable. -/
theorem hasDerivAt_fourierWave (ξ t : ℝ) :
    HasDerivAt (fourierWave ξ) (-fourierMultiplier ξ * fourierWave ξ t) t := by
  unfold fourierWave
  simpa [mul_comm] using
    (((hasDerivAt_id' t).ofReal_comp.const_mul (-fourierMultiplier ξ)).cexp)

/-- Fourier transform as an integral of the normalized wave. -/
theorem integral_fourierWave_mul (f : ℝ → ℂ) (ξ : ℝ) :
    (∫ t, fourierWave ξ t * f t) = 𝓕 f ξ := by
  simp only [fourierWave_eq,Real.fourier_eq',Real.inner_apply,smul_eq_mul]

/-- Multiplication by an oscillatory Fourier kernel preserves integrability. -/
theorem integrable_fourierWave_mul {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun t => fourierWave ξ t * f t) := by
  have hc : Continuous (fourierWave ξ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fourierWave ξ t).continuousAt
  apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact ae_of_all _ fun t => by change ‖fourierWave ξ t * f t‖ ≤ ‖f t‖; simp

/-- Integration by parts on an arbitrary oriented finite interval. -/
theorem integral_fourierWave_derivative {f g : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) (ξ a b : ℝ) :
    (∫ t in a..b, fourierWave ξ t * g t) =
      (fourierWave ξ b * f b - fourierWave ξ a * f a) +
        fourierMultiplier ξ * ∫ t in a..b, fourierWave ξ t * f t := by
  have hw : Continuous (fourierWave ξ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_fourierWave ξ t).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun t => -fourierMultiplier ξ * fourierWave ξ t)
    (fun t _ => hasDerivAt_fourierWave ξ t) (fun t _ => hf t)
    ((continuous_const.mul hw).intervalIntegrable a b) (hc.intervalIntegrable a b)
  simp_rw [mul_assoc (-fourierMultiplier ξ),intervalIntegral.integral_const_mul] at h
  rw [h,neg_mul,sub_neg_eq_add]

/-- At nonzero frequency, integration by parts twice isolates the only
terms depending on the endpoint values of f and its first derivative. -/
theorem integral_fourierWave_twice {f g h : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) {ξ : ℝ} (hξ : ξ ≠ 0) (a b : ℝ) :
    (∫ t in a..b, fourierWave ξ t * f t) =
      ((∫ t in a..b, fourierWave ξ t * h t) -
        (fourierWave ξ b * g b - fourierWave ξ a * g a) -
        fourierMultiplier ξ * (fourierWave ξ b * f b - fourierWave ξ a * f a)) /
        fourierMultiplier ξ ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  rw [integral_fourierWave_derivative hg hc,integral_fourierWave_derivative hf hgc,
    eq_div_iff (pow_ne_zero _ (fourierMultiplier_ne_zero hξ))]
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
