import AnalyticNumberTheory.AnalyticTools.Summation.TranslatedPoisson
import AnalyticNumberTheory.AnalyticTools.Transforms

/-! # Scaling the improper Poisson formula to arbitrary affine lattices -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology FourierTransform RealInnerProductSpace
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {f g h : ℝ → ℂ} {L R : ℂ} {a : ℝ}

/-- Positive dilations preserve the two one-sided convergence conditions
and the absolute integrability of the second derivative. -/
theorem ImproperFourierHypotheses.scale (H : ImproperFourierHypotheses f g h L R) (ha : 0 < a) :
    ImproperFourierHypotheses (fun t => f (a*t)) (fun t => (a:ℂ) * g (a*t))
      (fun t => (a:ℂ)^2 * h (a*t)) ((a:ℂ)⁻¹ * L) ((a:ℂ)⁻¹ * R) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => a*t) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  refine ⟨?_, ?_, continuous_const.mul (H.continuous.comp (continuous_const.mul continuous_id)),
    (H.integrable.comp_mul_left' ha.ne').const_mul _, ?_, ?_⟩
  · intro t
    simpa only [Complex.real_smul, comp_def] using (H.first _).scomp t (hd t)
  · intro t
    simpa only [Complex.real_smul, comp_def, pow_two, mul_assoc] using
      ((H.second _).scomp t (hd t)).const_mul (a:ℂ)
  · simp_rw [intervalIntegral.integral_comp_mul_left _ ha.ne', mul_zero, Complex.real_smul,
      ofReal_inv]
    exact (H.left.comp (tendsto_id.const_mul_atBot ha)).const_mul _
  · simp_rw [intervalIntegral.integral_comp_mul_left _ ha.ne', mul_zero, Complex.real_smul,
      ofReal_inv]
    exact (H.right.comp (tendsto_id.const_mul_atTop ha)).const_mul _

/-- A spatial dilation divides the frequency and the Fourier integral by
the scale. This identity uses the mass at frequency zero as well. -/
theorem secondDerivativeTransform_scale (m : ℂ) (h : ℝ → ℂ) (ha : 0 < a) (ξ : ℝ) :
    secondDerivativeTransform ((a:ℂ)⁻¹*m) (fun t => (a:ℂ)^2 * h (a*t)) ξ =
      (a:ℂ)⁻¹ * secondDerivativeTransform m h (ξ/a) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hF : 𝓕 (fun t : ℝ => (a:ℂ)^2 * h (a*t)) ξ =
      (a:ℂ)^2 * 𝓕 (fun t : ℝ => h (a*t)) ξ :=
    congr_fun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ)
      (fun t : ℝ => h (a*t)) ((a:ℂ)^2)) ξ
  have he : fourierMultiplier (ξ/a) = fourierMultiplier ξ / a := by
    rw [fourierMultiplier, fourierMultiplier, ofReal_div, mul_div_assoc]
  rw [secondDerivativeTransform_of_ne_zero _ _ hξ,
    secondDerivativeTransform_of_ne_zero _ _ (div_ne_zero hξ ha.ne'), hF,
    fourier_scale h ha.ne', abs_of_pos ha, ofReal_inv, he]
  have ha' := ofReal_ne_zero.mpr ha.ne'
  have hξ' := fourierMultiplier_ne_zero hξ
  field_simp

/-- The Fourier series on the lattice of spacing a and shift b is absolutely
convergent. It evaluates the periodization of the dilated function at b/a. -/
theorem hasSum_affine_improper_poisson (H : ImproperFourierHypotheses f g h L R)
    (ha : 0 < a) (b : ℝ) :
    HasSum (fun k : ℤ => exp (2 * Real.pi * I * k * (b/a:ℝ)) *
      ((a:ℂ)⁻¹ * secondDerivativeTransform (L+R) h (k/a)))
      (orderedPeriodization (fun t => f (a*t)) (b/a)) := by
  have ht := hasSum_translated_poisson (H.scale ha) (b/a)
  simp_rw [← mul_add, secondDerivativeTransform_scale _ _ ha] at ht
  exact ht

/-- On any compact set of shifts the two spatial cutoffs converge uniformly
to the Fourier sum on the reciprocal lattice. -/
theorem tendstoUniformlyOn_affine_improper_poisson (H : ImproperFourierHypotheses f g h L R)
    (ha : 0 < a) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun p : ℤ × ℤ => fun b : ℝ => ∑ n ∈ Finset.Ioc p.1 p.2, f (a*n+b))
      (fun b => ∑' k : ℤ, exp (2 * Real.pi * I * k * (b/a:ℝ)) *
        ((a:ℂ)⁻¹ * secondDerivativeTransform (L+R) h (k/a))) (atBot ×ˢ atTop) K := by
  have hc : Continuous (fun b : ℝ => b/a) := continuous_id.div_const a
  have ht := tendstoUniformlyOn_lattice (H.scale ha) (hK.image hc)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with p hp
  intro b hb
  rw [(hasSum_affine_improper_poisson H ha b).tsum_eq]
  simpa only [latticePartialSum, mul_add, mul_div_cancel₀ _ ha.ne'] using
    hp (b/a) (mem_image_of_mem _ hb)

/-- Poisson summation for each positive spacing and real shift, with
independent spatial cutoffs and a conditionally integrable original function. -/
theorem poisson_summation_affine_second_derivative (H : ImproperFourierHypotheses f g h L R)
    (ha : 0 < a) (b : ℝ) :
    Tendsto (fun p : ℤ × ℤ => ∑ n ∈ Finset.Ioc p.1 p.2, f (a*n+b))
      (atBot ×ˢ atTop) (𝓝 (∑' k : ℤ, exp (2 * Real.pi * I * k * (b/a:ℝ)) *
        ((a:ℂ)⁻¹ * secondDerivativeTransform (L+R) h (k/a)))) :=
  (tendstoUniformlyOn_affine_improper_poisson H ha (isCompact_singleton (x := b))).tendsto_at
    (mem_singleton b)

end AnalyticNumberTheory.AnalyticTools.Summation
