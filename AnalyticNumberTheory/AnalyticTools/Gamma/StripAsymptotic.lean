import AnalyticNumberTheory.AnalyticTools.Gamma.StripLogarithm

/-! # Relative errors for Gamma and its reciprocal at both ends of a strip -/

noncomputable section
open Complex Set Filter Bornology
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- A uniform relative error constant obtained by exponentiating the complex logarithm. -/
def gammaStripRelativeConst (a b : ℝ) : ℝ :=
  let C := logGammaStripConst a b
  (Real.exp C + 1) * C

private theorem strip_exp_error {a b t : ℝ} {z : ℂ} (ht : 1 ≤ |t|)
    (hz : ‖z‖ ≤ logGammaStripConst a b / |t|) :
    ‖exp z - 1‖ ≤ gammaStripRelativeConst a b / |t| := by
  let C := logGammaStripConst a b
  have hc : 0 < C := logGammaStripConst_pos a b
  have he : ‖exp z-1‖ ≤ (Real.exp C+1)*‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · exact (Complex.norm_exp_sub_one_le h).trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.one_le_exp_iff.mpr hc.le]) (norm_nonneg _))
    · have hr : z.re ≤ C := (re_le_norm z).trans (hz.trans (div_le_self hc.le ht))
      refine (norm_sub_le ..).trans ?_
      rw [norm_one, norm_exp]
      exact (add_le_add_left (Real.exp_le_exp.mpr hr) _).trans
        (le_mul_of_one_le_right (by positivity) h)
  rw [gammaStripRelativeConst, mul_div_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hz (by positivity))

/-- Uniform relative error of the complex Stirling formula with the oscillating factor retained. -/
theorem norm_Gamma_div_strip_main_sub_one_le {a b σ t : ℝ} (hσ : σ ∈ Icc a b) (ht : 1 ≤ |t|) :
    ‖Gamma ((σ:ℂ)+t*I) / gammaStripMain σ t - 1‖ ≤ gammaStripRelativeConst a b / |t| := by
  have ht0 := abs_pos.mp (zero_lt_one.trans_le ht)
  have h := strip_exp_error ht (norm_logGamma_sub_strip_main_le hσ ht)
  rwa [exp_sub, exp_logGamma (add_mul_I_mem_slitPlane σ ht0), exp_logGammaStripMain σ ht0] at h

/-- The same relative error holds for the reciprocal approximation, since negation
does not change the size of the logarithmic error. -/
theorem norm_strip_main_div_Gamma_sub_one_le {a b σ t : ℝ} (hσ : σ ∈ Icc a b) (ht : 1 ≤ |t|) :
    ‖gammaStripMain σ t / Gamma ((σ:ℂ)+t*I) - 1‖ ≤ gammaStripRelativeConst a b / |t| := by
  have ht0 := abs_pos.mp (zero_lt_one.trans_le ht)
  have h := norm_logGamma_sub_strip_main_le hσ ht
  rw [norm_sub_rev] at h
  have he := strip_exp_error ht h
  rwa [exp_sub, exp_logGamma (add_mul_I_mem_slitPlane σ ht0), exp_logGammaStripMain σ ht0] at he

/-- A formula with positive exponential growth for the reciprocal amplitude. -/
theorem inv_gammaStripAmplitude (σ t : ℝ) :
    (gammaStripAmplitude σ t)⁻¹ =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (Real.pi/2 * |t|) * |t|^(1/2-σ) := by
  rw [gammaStripAmplitude, mul_inv, mul_inv, ← Real.exp_neg,
    show 1/2-σ = -(σ-1/2) by ring, Real.rpow_neg (abs_nonneg _)]
  congr 2
  ring_nf

/-- The reciprocal modulus is asymptotic to the reciprocal amplitude with relative
error at most the same constant divided by the absolute height. -/
theorem abs_inv_norm_Gamma_div_sub_one_le {a b σ t : ℝ} (hσ : σ ∈ Icc a b) (ht : 1 ≤ |t|) :
    |‖Gamma ((σ:ℂ)+t*I)‖⁻¹ / (gammaStripAmplitude σ t)⁻¹ - 1| ≤
      gammaStripRelativeConst a b / |t| := by
  have h := (abs_norm_sub_norm_le _ _).trans (norm_strip_main_div_Gamma_sub_one_le hσ ht)
  rwa [norm_div, norm_gammaStripMain σ (abs_pos.mp (zero_lt_one.trans_le ht)), norm_one,
    ← inv_div_inv] at h

private theorem strip_uniform_ratio (a b : ℝ) (f : ℝ → ℝ → ℂ)
    (hf : ∀ {σ t : ℝ}, σ ∈ Icc a b → 1 ≤ |t| →
      ‖f t σ - 1‖ ≤ gammaStripRelativeConst a b / |t|) :
    TendstoUniformlyOn f (fun _ => 1) (cobounded ℝ) (Icc a b) := by
  have h : Tendsto (fun t : ℝ => |t|) (cobounded ℝ) atTop := by
    exact (tendsto_norm_cobounded_atTop (E := ℝ)).congr fun t => Real.norm_eq_abs t
  have h0 : Tendsto (fun t : ℝ => gammaStripRelativeConst a b / |t|)
      (cobounded ℝ) (𝓝 0) := tendsto_const_nhds.div_atTop h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h.eventually_ge_atTop 1, h0.eventually (Iio_mem_nhds hε)] with t ht he
  intro σ hσ
  rw [dist_comm, dist_eq_norm]
  exact (hf hσ ht).trans_lt he

/-- Uniform convergence of the complex quotient as |t| tends to infinity. -/
theorem tendstoUniformlyOn_Gamma_div_strip_main (a b : ℝ) :
    TendstoUniformlyOn (fun t σ : ℝ => Gamma ((σ:ℂ)+t*I) / gammaStripMain σ t)
      (fun _ => 1) (cobounded ℝ) (Icc a b) :=
  strip_uniform_ratio a b _ (fun hσ ht => norm_Gamma_div_strip_main_sub_one_le hσ ht)

/-- Uniform convergence of the reciprocal quotient as |t| tends to infinity. -/
theorem tendstoUniformlyOn_strip_main_div_Gamma (a b : ℝ) :
    TendstoUniformlyOn (fun t σ : ℝ => gammaStripMain σ t / Gamma ((σ:ℂ)+t*I))
      (fun _ => 1) (cobounded ℝ) (Icc a b) :=
  strip_uniform_ratio a b _ (fun hσ ht => norm_strip_main_div_Gamma_sub_one_le hσ ht)

end AnalyticNumberTheory.AnalyticTools.Gamma
