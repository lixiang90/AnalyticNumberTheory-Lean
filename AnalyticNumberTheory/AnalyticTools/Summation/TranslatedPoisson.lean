import AnalyticNumberTheory.AnalyticTools.Summation.UniformPeriodization
import Mathlib.Analysis.Fourier.AddCircle

/-! # Translated Poisson summation and Fourier coefficients of the periodization -/

noncomputable section
open MeasureTheory Filter Set Complex AddCircle
open scoped Topology FourierTransform RealInnerProductSpace
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {f g h : ℝ → ℂ} {L R : ℂ}

/-- Translation preserves total mass and introduces a positive Fourier
phase. The formula includes zero frequency. -/
theorem secondDerivativeTransform_translate (m : ℂ) (h : ℝ → ℂ) (x ξ : ℝ) :
    secondDerivativeTransform m (fun t => h (t+x)) ξ =
      exp (2 * Real.pi * I * ξ * x) * secondDerivativeTransform m h ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have he := congr_fun
    (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) h x) ξ
  change 𝓕 (fun u : ℝ => h (u+x)) ξ = Real.fourierChar (inner ℝ x ξ) • 𝓕 h ξ at he
  rw [secondDerivativeTransform_of_ne_zero _ _ hξ,
    secondDerivativeTransform_of_ne_zero _ _ hξ, he, ← mul_div_assoc]
  simp [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply]
  congr 3
  ring

/-- Poisson summation at every shifted lattice under separate one-sided
improper convergence. The frequency series is absolutely convergent. -/
theorem hasSum_translated_poisson (H : ImproperFourierHypotheses f g h L R) (x : ℝ) :
    HasSum (fun k : ℤ =>
      exp (2 * Real.pi * I * k * x) * secondDerivativeTransform (L+R) h k)
      (orderedPeriodization f x) := by
  have hx := H.translate x
  have he := (poisson_summation_two_cutoffs hx).limUnder_eq
  unfold orderedPeriodization latticePartialSum
  rw [he]
  refine (hasSum_secondDerivativeTransform _ hx.integrable).summable.hasSum.congr_fun ?_
  intro k
  rw [show L + (∫ t in (0:ℝ)..x, f t) + (R - ∫ t in (0:ℝ)..x, f t) = L+R by ring,
    secondDerivativeTransform_translate, ofReal_intCast]

/-- The Fourier series converges uniformly for all real shifts, even with
arbitrary finite frequency sets tending to the full integer lattice. -/
theorem tendstoUniformly_translated_poisson (H : ImproperFourierHypotheses f g h L R) :
    TendstoUniformly (fun s : Finset ℤ => fun x : ℝ => ∑ k ∈ s,
      exp (2 * Real.pi * I * k * x) * secondDerivativeTransform (L+R) h k)
      (orderedPeriodization f) atTop := by
  have hs := (hasSum_secondDerivativeTransform (L+R) H.integrable).summable.norm
  rw [show orderedPeriodization f = (fun x : ℝ => ∑' k : ℤ,
    exp (2 * Real.pi * I * k * x) * secondDerivativeTransform (L+R) h k) from
    funext fun x => (hasSum_translated_poisson H x).tsum_eq.symm]
  refine tendstoUniformly_tsum hs ?_
  intro k x
  rw [norm_mul, show 2 * (Real.pi:ℂ) * I * k * x = ((2 * Real.pi * k * x:ℝ):ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I, one_mul]

private theorem hasSum_circle_poisson (H : ImproperFourierHypotheses f g h L R) (x : ℝ) :
    HasSum (fun k : ℤ => fourier k (x : UnitAddCircle) • secondDerivativeTransform (L+R) h k)
      (orderedPeriodization f x) := by
  simpa only [fourier_coe_apply, ofReal_one, div_one, smul_eq_mul] using
    hasSum_translated_poisson H x

/-- The ordered periodization has period one. -/
theorem periodic_orderedPeriodization (H : ImproperFourierHypotheses f g h L R) :
    Function.Periodic (orderedPeriodization f) 1 := by
  intro x
  have hx := hasSum_circle_poisson H (x+1)
  rw [coe_add_period] at hx
  exact hx.unique (hasSum_circle_poisson H x)

/-- The derivative of the ordered periodization also has period one. -/
theorem periodic_orderedPeriodization_derivative (H : ImproperFourierHypotheses f g h L R) :
    Function.Periodic (orderedPeriodization g) 1 := by
  intro x
  have hd := (hasDerivAt_orderedPeriodization H (x+1)).comp_add_const x 1
  simp_rw [periodic_orderedPeriodization H _] at hd
  exact hd.unique (hasDerivAt_orderedPeriodization H x)

/-- Every Fourier coefficient of the periodization on the circle is the
corresponding sample of the improper Fourier transform. -/
theorem fourierCoeff_orderedPeriodization (H : ImproperFourierHypotheses f g h L R) :
    fourierCoeff (periodic_orderedPeriodization H).lift =
      fun k : ℤ => secondDerivativeTransform (L+R) h k := by
  apply fourierCoeff_eq_of_hasSum
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact hasSum_circle_poisson H t

/-- The unit-interval coefficient formula, expressed without the quotient circle. -/
theorem fourierCoeffOn_orderedPeriodization (H : ImproperFourierHypotheses f g h L R) (k : ℤ) :
    fourierCoeffOn zero_lt_one (orderedPeriodization f) k =
      secondDerivativeTransform (L+R) h k := by
  have he : fourierCoeff (periodic_orderedPeriodization H).lift k =
      secondDerivativeTransform (L+R) h k := congr_fun (fourierCoeff_orderedPeriodization H) k
  rw [← he, fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
  simp_rw [smul_eq_mul, fourier_coe_apply]
  simp only [sub_zero, Function.Periodic.lift_coe]

/-- If the original function is integrable, both translated Poisson series
are unconditionally convergent and the ordinary Fourier transform suffices. -/
theorem translated_poisson_of_integrable (H : ImproperFourierHypotheses f g h L R)
    (hi : Integrable f) (x : ℝ) :
    Summable (fun n : ℤ => f (n+x)) ∧
      HasSum (fun k : ℤ => exp (2 * Real.pi * I * k * x) * 𝓕 f k) (∑' n : ℤ, f (n+x)) := by
  have hx := H.translate x
  have hs := (summable_samples_of_integrable_second_derivative hx.first hx.second hx.continuous
    hx.integrable ((measurePreserving_add_right volume x).integrable_comp_of_integrable hi)).1
  refine ⟨hs, ?_⟩
  simpa only [secondDerivativeTransform_eq_fourier H hi, orderedPeriodization_eq_tsum f x hs]
    using hasSum_translated_poisson H x

end AnalyticNumberTheory.AnalyticTools.Summation
