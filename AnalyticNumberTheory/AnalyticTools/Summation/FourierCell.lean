import AnalyticNumberTheory.AnalyticTools.ExponentialMeans
import AnalyticNumberTheory.AnalyticTools.ComplexFourierInversion

/-! # A unit frequency interval as a single Fourier sample

Averaging the Fourier transform over a cell of length one is the same
as sampling after multiplication by sinc(πt). This identity passes from
continuous Fourier inversion to symmetric Fourier series without assuming
absolute summability of the samples.
-/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped FourierTransform Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Fourier transform of the centered unit interval. -/
def poissonWindow (x : ℝ) : ℂ := Real.sinc (Real.pi*x)

@[simp] theorem poissonWindow_zero : poissonWindow 0 = 1 := by simp [poissonWindow]

/-- The window is nonzero on the closed interval of radius one half. -/
theorem poissonWindow_ne_zero {x : ℝ} (hx : x ∈ Icc (-(1/2:ℝ)) (1/2)) :
    poissonWindow x ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply (Real.sinc_pos _).ne'
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact mul_lt_of_lt_one_right Real.pi_pos ((abs_le.mpr hx).trans_lt (by norm_num))

private theorem window_integral (x : ℝ) :
    (∫ u in (-(1/2:ℝ))..1/2, Complex.exp (((-2*Real.pi*(x*u):ℝ):ℂ)*I)) =
      poissonWindow x := by
  have h := symmetricMean_exp (T := (1/2:ℝ)) (by norm_num) (-2*Real.pi*x)
  rw [symmetricMean, show -2*Real.pi*x*(1/2) = -(Real.pi*x) by ring, Real.sinc_neg] at h
  norm_num [poissonWindow, mul_assoc] at h ⊢
  exact h

/-- Smoothness at the removable singularity follows by writing the sinc
function as the transform of a compactly supported function. -/
theorem contDiff_poissonWindow : ContDiff ℝ 1 poissonWindow := by
  let J := Ioc (-(1/2:ℝ)) (1/2)
  let F := J.indicator (fun _ : ℝ => (1:ℂ))
  have he : poissonWindow = 𝓕 F := by
    funext x
    rw [← window_integral, intervalIntegral.integral_of_le (by norm_num), Real.fourier_eq',
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases h : t ∈ J
    · dsimp only [F]
      rw [indicator_of_mem h, indicator_of_mem h, Real.inner_apply, smul_eq_mul, mul_one, mul_comm t x]
    · dsimp only [F]
      rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
  rw [he]
  apply Real.contDiff_fourier (N := 1)
  intro n _
  have hi : Integrable (J.indicator (fun t : ℝ => ‖t‖ ^ n)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (((continuous_id.norm.pow n).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  refine hi.congr (ae_of_all _ fun t => ?_)
  by_cases h : t ∈ J <;> simp [F,h]

private def phase (x u : ℝ) : ℂ := Complex.exp (((-2*Real.pi*(x*u):ℝ):ℂ)*I)

private theorem phase_integral (x r : ℝ) :
    (∫ u in r-1/2..r+1/2, phase x u) = phase x r * poissonWindow x := by
  rw [sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left (phase x) r,
    ← window_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [phase]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- An exact unit-cell identity for Fourier transforms of complex integrable functions. -/
theorem integral_fourier_cell {f : ℝ → ℂ} (hf : Integrable f) (r : ℝ) :
    (∫ u in r-1/2..r+1/2, 𝓕 f u) = 𝓕 (fun t => poissonWindow t * f t) r := by
  let μ := volume.restrict (Ioc (r-1/2) (r+1/2))
  let H := fun (u t : ℝ) => phase t u * f t
  have hi : Integrable (uncurry H) (μ.prod volume) := by
    have hc : Continuous (fun p : ℝ × ℝ => phase p.2 p.1) := by unfold phase; fun_prop
    have h := hf.comp_snd μ
    apply h.norm.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable)
    exact ae_of_all _ fun p => by
      change ‖phase p.2 p.1 * f p.2‖ ≤ ‖f p.2‖
      rw [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [Real.fourier_eq', Real.inner_apply, smul_eq_mul]
  change (∫ u, ∫ t, H u t ∂volume ∂μ) = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change (∫ u in Ioc (r-1/2) (r+1/2), phase t u * f t) = phase t r * (poissonWindow t * f t)
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
    phase_integral, mul_assoc]

end AnalyticNumberTheory.AnalyticTools.Summation
