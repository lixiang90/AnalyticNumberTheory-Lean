import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.AnnulusEquality

/-! # Logarithmic weights in the equality case of the three-circles theorem -/

noncomputable section
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {r₁ r r₂ P M Q : ℝ}

/-- For three strictly ordered positive radii, both interpolation weights are positive. -/
theorem three_circles_weight_mem_Ioo (hr₁ : 0 < r₁) (hl : r₁ < r) (hr : r < r₂) :
    Real.log (r/r₁) / Real.log (r₂/r₁) ∈ Set.Ioo (0:ℝ) 1 := by
  have ha : 0 < Real.log (r/r₁) := Real.log_pos ((one_lt_div hr₁).mpr hl)
  have hb := Real.log_lt_log (div_pos (hr₁.trans hl) hr₁) (div_lt_div_of_pos_right hr hr₁)
  exact ⟨div_pos ha (ha.trans hb), (div_lt_one (ha.trans hb)).mpr hb⟩

/-- Taking a positive real power converts the geometric interpolation identity into
the symmetric product-of-powers identity, even when a maximum vanishes. -/
theorem three_circles_weights_eq_iff (hr₁ : 0 < r₁) (hl : r₁ < r) (hr : r < r₂)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hQ : 0 ≤ Q) :
    M ^ Real.log (r₂/r₁) = P ^ Real.log (r₂/r) * Q ^ Real.log (r/r₁) ↔
      M = P ^ (1 - Real.log (r/r₁) / Real.log (r₂/r₁)) *
        Q ^ (Real.log (r/r₁) / Real.log (r₂/r₁)) := by
  have hr₀ := hr₁.trans hl
  have hr₂ := hr₀.trans hr
  have hlog := Real.log_pos ((one_lt_div hr₁).mpr (hl.trans hr))
  have he : (1 - Real.log (r/r₁) / Real.log (r₂/r₁)) * Real.log (r₂/r₁) =
      Real.log (r₂/r) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hlog.ne', Real.log_div hr₂.ne' hr₁.ne',
      Real.log_div hr₀.ne' hr₁.ne', Real.log_div hr₂.ne' hr₀.ne']
    ring
  rw [← Real.rpow_left_inj hM
    (mul_nonneg (Real.rpow_nonneg hP _) (Real.rpow_nonneg hQ _)) hlog.ne',
    Real.mul_rpow (Real.rpow_nonneg hP _) (Real.rpow_nonneg hQ _),
    ← Real.rpow_mul hP, ← Real.rpow_mul hQ, he, div_mul_cancel₀ _ hlog.ne']

/-- Every power law with a nonnegative coefficient saturates the three-radii identity.
The exponent can be negative and the coefficient can be zero. -/
theorem mul_zpow_three_circles_eq (hr₁ : 0 < r₁) (hl : r₁ < r) (hr : r < r₂)
    {C : ℝ} (hC : 0 ≤ C) (n : ℤ) :
    (C * r^n) ^ Real.log (r₂/r₁) =
      (C * r₁^n) ^ Real.log (r₂/r) * (C * r₂^n) ^ Real.log (r/r₁) := by
  have hr₀ := hr₁.trans hl
  have hr₂ := hr₀.trans hr
  rcases hC.eq_or_lt with he|hc
  · subst C
    rw [zero_mul, zero_mul, zero_mul, Real.zero_rpow (Real.log_pos
      ((one_lt_div hr₁).mpr (hl.trans hr))).ne',
      Real.zero_rpow (Real.log_pos ((one_lt_div hr₀).mpr hr)).ne', zero_mul]
  · rw [Real.rpow_def_of_pos (by positivity : 0 < C * r^n),
        Real.rpow_def_of_pos (by positivity : 0 < C * r₁^n),
        Real.rpow_def_of_pos (by positivity : 0 < C * r₂^n), ← Real.exp_add,
        Real.log_mul hc.ne' (by positivity), Real.log_mul hc.ne' (by positivity),
        Real.log_mul hc.ne' (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow,
        Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr₂.ne' hr₀.ne', Real.log_div hr₀.ne' hr₁.ne']
    congr 1
    ring

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
