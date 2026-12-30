import AnalyticNumberTheory.AnalyticTools.BromwichKernel
import AnalyticNumberTheory.AnalyticTools.MellinTruncation
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Absolute convergence of vertical inverse integrals

On a fixed vertical line, both inversion weights have constant norm
as functions of the height. Absolute integrability of the transformed
function alone therefore suffices for passage to the full integral.
-/

noncomputable section
open MeasureTheory Complex Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- A real exponential weight has bounded variation on every compact
interval, for every sign of its exponent. -/
theorem boundedVariationOn_exp_mul (k A B : ℝ) :
    BoundedVariationOn (fun u : ℝ => Real.exp (k*u)) (Icc A B) := by
  have hd : ContDiffOn ℝ 1 (fun u : ℝ => Real.exp (k*u)) (Icc A B) := by fun_prop
  obtain ⟨C,hC⟩ := hd.exists_lipschitzOnWith (by norm_num) (convex_Icc A B) isCompact_Icc
  have hi : BoundedVariationOn id (Icc A B) := by
    rw [BoundedVariationOn, eVariationOn_id_Icc]
    exact ENNReal.ofReal_ne_top
  exact hC.comp_boundedVariationOn (fun _ hu => hu) hi

private theorem vertical_integrable_mul {W G : ℝ → ℂ} {c : ℝ} (hw : Continuous W)
    (hc : ∀ t, ‖W t‖ = c) (hg : Integrable G) : Integrable (fun t => W t * G t) := by
  refine (hg.norm.const_mul c).mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with t
  change ‖W t * G t‖ ≤ c * ‖G t‖
  rw [norm_mul,hc]

/-- For positive x, absolute integrability on the vertical line makes
the inverse Mellin integral the limit of its symmetric truncations. -/
theorem tendsto_truncatedMellinInverse {F : ℂ → ℂ} {σ x : ℝ} (hx : 0 < x)
    (hF : Integrable (fun t : ℝ => F ((σ:ℂ)+t*I))) :
    Tendsto (truncatedMellinInverse F σ x) atTop (𝓝 (mellinInv σ F x)) := by
  let W := fun t : ℝ => (x:ℂ) ^ (-((σ:ℂ)+t*I))
  have hw : Continuous W := by
    have hn := Complex.ofReal_ne_zero.mpr hx.ne'
    simp only [W,Complex.cpow_def_of_ne_zero hn]
    fun_prop
  have hc (t : ℝ) : ‖W t‖ = x ^ (-σ) := by
    simp [W,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have h := intervalIntegral_tendsto_integral (vertical_integrable_mul hw hc hF)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  unfold truncatedMellinInverse
  simpa only [mellinInv,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_eq_mul,W,id_eq] using!
      h.const_mul (1/(2*Real.pi:ℂ))

/-- The full Bromwich integral is the limit of its symmetric truncations
at every real x if the transformed function is integrable on the line. -/
theorem tendsto_truncatedBromwich {F : ℂ → ℂ} {σ : ℝ}
    (hF : Integrable (fun t : ℝ => F ((σ:ℂ)+t*I))) (x : ℝ) :
    Tendsto (truncatedBromwich F σ x) atTop (𝓝 (bromwichIntegral F σ x)) := by
  let W := fun t : ℝ => Complex.exp (((σ:ℂ)+t*I)*x)
  have hw : Continuous W := by unfold W; fun_prop
  have hc (t : ℝ) : ‖W t‖ = Real.exp (σ*x) := by simp [W,Complex.norm_exp]
  have h := intervalIntegral_tendsto_integral (vertical_integrable_mul hw hc hF)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  rw [bromwichIntegral,div_eq_inv_mul]
  unfold truncatedBromwich
  simpa only [one_div,W,id_eq] using! h.const_mul (1/(2*Real.pi:ℂ))

end AnalyticNumberTheory.AnalyticTools
