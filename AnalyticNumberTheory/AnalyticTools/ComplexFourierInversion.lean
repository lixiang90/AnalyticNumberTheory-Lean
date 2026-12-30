import AnalyticNumberTheory.AnalyticTools.FourierJordanInversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Dirichlet–Jordan inversion for complex Fourier integrals -/

noncomputable section
open MeasureTheory Filter Set Complex Function
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools

/-- Multiplying the input by a complex scalar multiplies every symmetric
inverse Fourier integral by the same scalar. -/
theorem truncatedFourierInverse_smul (c : ℂ) (f : ℝ → ℂ) (x R : ℝ) :
    truncatedFourierInverse (c • f) x R = c * truncatedFourierInverse f x R := by
  let g := fun t : ℝ => f (t+x)
  have h : 𝓕 (c • g) = c • 𝓕 g :=
    VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) g c
  change (∫ ξ in -R..R, 𝓕 (c • g) ξ) = c * ∫ ξ in -R..R, 𝓕 g ξ
  rw [h]
  exact intervalIntegral.integral_const_mul _ _

/-- Real and imaginary parts can be inverted separately at every finite
cutoff, even if the Fourier transform itself is not integrable. -/
theorem truncatedFourierInverse_re_im {f : ℝ → ℂ} (hf : Integrable f) (x R : ℝ) :
    truncatedFourierInverse f x R =
      truncatedFourierInverse (fun t => ((f t).re:ℂ)) x R +
      I * truncatedFourierInverse (fun t => ((f t).im:ℂ)) x R := by
  let g := fun t => ((f t).im:ℂ)
  have hg : Integrable g := hf.im.ofReal
  have he : f - I • g = fun t => ((f t).re:ℂ) := by
    funext t
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm I]
    exact sub_eq_iff_eq_add.mpr (Complex.re_add_im (f t)).symm
  have h := truncatedFourierInverse_sub hf (hg.smul I) x R
  rw [he,truncatedFourierInverse_smul] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

/-- Complex Dirichlet–Jordan inversion. Absolute integrability on the
line and bounded variation near x suffice to recover the midpoint of the
one-sided limits, independently of the assigned value at x. -/
theorem complex_fourier_jordan_inversion {f : ℝ → ℂ} {a x b : ℝ} (hf : Integrable f)
    (hax : a < x) (hxb : x < b) (hv : BoundedVariationOn f (Icc a b)) :
    Tendsto (truncatedFourierInverse f x) atTop (𝓝 ((leftLim f x + rightLim f x)/2)) := by
  have hr := fourier_jordan_inversion (f := Complex.re ∘ f) hf.re hax hxb
    (Complex.reCLM.lipschitzWith.comp_boundedVariationOn hv)
  have hi := fourier_jordan_inversion (f := Complex.im ∘ f) hf.im hax hxb
    (Complex.imCLM.lipschitzWith.comp_boundedVariationOn hv)
  have hm : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb
  obtain ⟨L,hL⟩ := hv.exists_tendsto_left x
  obtain ⟨R,hR⟩ := hv.exists_tendsto_right x
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hm)] at hL hR
  rw [leftLim_eq_of_tendsto hL,rightLim_eq_of_tendsto hR]
  rw [leftLim_eq_of_tendsto ((Complex.continuous_re.tendsto L).comp hL),
    rightLim_eq_of_tendsto ((Complex.continuous_re.tendsto R).comp hR)] at hr
  rw [leftLim_eq_of_tendsto ((Complex.continuous_im.tendsto L).comp hL),
    rightLim_eq_of_tendsto ((Complex.continuous_im.tendsto R).comp hR)] at hi
  have h := hr.add (hi.const_mul I)
  have he : ((L.re:ℂ)+R.re)/2 + I * (((L.im:ℂ)+R.im)/2) = (L+R)/2 := by
    linear_combination (Complex.re_add_im L) / 2 + (Complex.re_add_im R) / 2
  rw [he] at h
  exact h.congr (fun T => (truncatedFourierInverse_re_im hf x T).symm)

/-- If the transform is absolutely integrable, symmetric truncation
converges to the full inverse integral at every x. -/
theorem tendsto_truncatedFourierInverse {f : ℝ → ℂ} (hF : Integrable (𝓕 f)) (x : ℝ) :
    Tendsto (truncatedFourierInverse f x) atTop (𝓝 (𝓕⁻ (𝓕 f) x)) := by
  let K := fun ξ : ℝ => Complex.exp (((2 * Real.pi * (x*ξ) : ℝ) : ℂ) * I) * 𝓕 f ξ
  have hK : Integrable K := by
    apply hF.norm.mono' ((by fun_prop : Continuous
      (fun ξ : ℝ => Complex.exp (((2 * Real.pi * (x*ξ) : ℝ) : ℂ) * I))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable)
    filter_upwards with ξ
    change ‖K ξ‖ ≤ ‖𝓕 f ξ‖
    simp only [K,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  have he : 𝓕⁻ (𝓕 f) x = ∫ ξ, K ξ := by
    rw [Real.fourierInv_eq']
    simp [K,RCLike.inner_apply]
  rw [he]
  exact (intervalIntegral_tendsto_integral hK tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).congr fun R =>
      (truncatedFourierInverse_eq_integral f x R).symm

/-- With absolute integrability on both sides, the inverse integral
equals the midpoint at every point of locally bounded variation. -/
theorem fourier_inverse_eq_midpoint {f : ℝ → ℂ} {a x b : ℝ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) (hax : a < x) (hxb : x < b)
    (hv : BoundedVariationOn f (Icc a b)) :
    𝓕⁻ (𝓕 f) x = (leftLim f x + rightLim f x)/2 :=
  tendsto_nhds_unique (tendsto_truncatedFourierInverse hF x)
    (complex_fourier_jordan_inversion hf hax hxb hv)

end AnalyticNumberTheory.AnalyticTools
