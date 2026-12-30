import AnalyticNumberTheory.AnalyticTools.Summation.PeriodizedIntegral
import AnalyticNumberTheory.AnalyticTools.Summation.PeriodizedLimits
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonInterval

/-! # Symmetric Poisson summation on the real line for BV functions -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- At each integer frequency, integrating the periodization over one
period gives the Fourier transform of the original function. Integrability
alone suffices for this identity. -/
theorem intervalFourierSample_integerPeriodization {f : ℝ → ℂ} (hf : Integrable f)
    (y : ℝ) (k : ℤ) :
    intervalFourierSample (integerPeriodization f) y (y+1) k = 𝓕 f (k:ℝ) := by
  let p := fun t : ℝ => Complex.exp (((-2*Real.pi*(t*k):ℝ):ℂ)*I)
  let g := fun t => p t * f t
  have hg : Integrable g := by
    have hc : Continuous p := by unfold p; fun_prop
    apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      change ‖p t * f t‖ ≤ ‖f t‖
      unfold p
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have he : 𝓕 f (k:ℝ) = ∫ t, g t := by
    simp only [Real.fourier_eq', Real.inner_apply, smul_eq_mul, g, p]
  rw [he, ← integral_integerPeriodization hg y, intervalFourierSample]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [integerPeriodization, g, p]
  simp_rw [fourierPhase_int_translate,tsum_mul_left]

/-- Poisson summation at jumps on the whole real line. For an integrable
complex BV function, the symmetric frequency sums converge to the absolutely
summable lattice of midpoints. No Fourier decay hypothesis is imposed. -/
theorem poisson_summation_bv {f : ℝ → ℂ} (hf : Integrable f) (hv : BoundedVariationOn f univ) :
    Tendsto (symmetricFourierSamples f) atTop (𝓝 (∑' n : ℤ, fourierMidpoint f n)) := by
  let y : ℝ := -(1/2)
  have h := poisson_summation_interval_bv (show y ≤ y+1 by linarith)
    (boundedVariationOn_integerPeriodization hf hv y)
  have ha : ⌈y⌉ = (0:ℤ) := Int.ceil_eq_iff.mpr (by norm_num [y])
  have hb : ⌊y+1⌋ = (0:ℤ) := Int.floor_eq_iff.mpr (by norm_num [y])
  have hm : (0:ℝ) ∈ Ioo y (y+1) := by norm_num [y]
  rw [ha, hb, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero, intervalMidpoint_interior _ hm] at h
  rw [(hasSum_fourierMidpoint hf hv).tsum_eq]
  apply h.congr
  intro N
  exact Finset.sum_congr rfl fun k _ => intervalFourierSample_integerPeriodization hf y k

/-- At points of continuity the Fourier midpoint agrees with the assigned value. -/
theorem fourierMidpoint_of_continuousAt {f : ℝ → ℂ} {x : ℝ} (h : ContinuousAt f x) :
    fourierMidpoint f x = f x := by
  have hl : Tendsto f (𝓝[<] x) (𝓝 (f x)) := h.mono_left nhdsWithin_le_nhds
  have hr : Tendsto f (𝓝[>] x) (𝓝 (f x)) := h.mono_left nhdsWithin_le_nhds
  rw [fourierMidpoint, leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hr]
  ring

/-- For an integrable BV function continuous at each integer, the usual
integer samples can be used in symmetric Poisson summation. -/
theorem poisson_summation_bv_of_continuousAt_int {f : ℝ → ℂ} (hf : Integrable f)
    (hv : BoundedVariationOn f univ) (hc : ∀ n : ℤ, ContinuousAt f n) :
    Tendsto (symmetricFourierSamples f) atTop (𝓝 (∑' n : ℤ, f n)) := by
  simpa only [fun n : ℤ => fourierMidpoint_of_continuousAt (hc n)] using poisson_summation_bv hf hv

end AnalyticNumberTheory.AnalyticTools.Summation
