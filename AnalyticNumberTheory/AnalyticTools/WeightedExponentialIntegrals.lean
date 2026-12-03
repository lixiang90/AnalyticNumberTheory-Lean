import AnalyticNumberTheory.AnalyticTools.ExponentialMeans

/-! # Weighted integral bounds for absolutely convergent exponential series -/

noncomputable section

open Complex MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools

/-- An interval-integrable multiplier may be inserted before integrating an
absolutely summable exponential expansion term by term. -/
theorem hasSum_weighted_exponential_integrals {ι : Type*} [Countable ι]
    (c : ι → ℂ) (ω : ι → ℝ) (hc : Summable (fun j => ‖c j‖))
    {w : ℝ → ℂ} {a b : ℝ} (hw : IntervalIntegrable w volume a b) :
    HasSum (fun j => c j * ∫ t : ℝ in a..b, w t * Complex.exp ((ω j * t : ℝ) * I))
      (∫ t : ℝ in a..b, w t * exponentialSeries c ω t) := by
  let F (j : ι) (t : ℝ) := c j * (w t * Complex.exp ((ω j * t : ℝ) * I))
  have hnorm (j : ι) (t : ℝ) : ‖F j t‖ = ‖c j‖ * ‖w t‖ := by
    simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h : HasSum (fun j => ∫ t : ℝ in a..b, F j t) (∫ t : ℝ in a..b, w t * exponentialSeries c ω t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun j t => ‖c j‖ * ‖w t‖)
    · intro j
      exact aestronglyMeasurable_const.mul (hw.def'.aestronglyMeasurable.mul
        (show Continuous (fun t : ℝ => Complex.exp ((ω j * t : ℝ) * I)) by fun_prop).aestronglyMeasurable)
    · exact fun j => .of_forall fun t _ => (hnorm j t).le
    · exact .of_forall fun t _ => hc.mul_right _
    · simpa only [tsum_mul_right] using hw.norm.const_mul (∑' j, ‖c j‖)
    · refine .of_forall fun t _ => ?_
      have he : Summable (fun j => c j * Complex.exp ((ω j * t : ℝ) * I)) :=
        hc.of_norm_bounded fun j => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (he.hasSum.mul_left (w t)).congr_fun fun j => by dsimp only [F]; ring
  simpa only [F, intervalIntegral.integral_const_mul] using h

/-- A uniform oscillatory estimate for the individual modes bounds the whole
weighted integral by the same estimate times the absolute coefficient sum. -/
theorem norm_integral_weighted_exponentialSeries_le {ι : Type*} [Countable ι]
    (c : ι → ℂ) (ω : ι → ℝ) (hc : Summable (fun j => ‖c j‖))
    {w : ℝ → ℂ} {a b H : ℝ} (hw : IntervalIntegrable w volume a b)
    (hH : ∀ j, ‖∫ t : ℝ in a..b, w t * Complex.exp ((ω j * t : ℝ) * I)‖ ≤ H) :
    ‖∫ t : ℝ in a..b, w t * exponentialSeries c ω t‖ ≤ H * ∑' j, ‖c j‖ := by
  have h := hasSum_weighted_exponential_integrals c ω hc hw
  rw [← h.tsum_eq, ← tsum_mul_left]
  have hterm (j : ι) :
      ‖c j * ∫ t : ℝ in a..b, w t * Complex.exp ((ω j * t : ℝ) * I)‖ ≤ H * ‖c j‖ := by
    rw [norm_mul, mul_comm H]
    exact mul_le_mul_of_nonneg_left (hH j) (norm_nonneg _)
  have hsum := (hc.mul_left H).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm (hc.mul_left H))

end AnalyticNumberTheory.AnalyticTools
