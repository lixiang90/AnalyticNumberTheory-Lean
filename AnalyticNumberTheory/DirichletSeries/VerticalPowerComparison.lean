import AnalyticNumberTheory.DirichletSeries.VerticalOrder

/-! # Exact vertical order from two-sided power bounds -/

noncomputable section

open Filter Complex Asymptotics

namespace AnalyticNumberTheory.DirichletSeries

/-- A two-sided power comparison at large heights characterizes every admissible exponent, including negative exponents. -/
theorem hasVerticalOrder_iff_of_power_bounds {F : ℂ → ℂ} {σ μ T c C : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, T ≤ |t| → c*|t|^μ ≤ ‖F ((σ : ℂ)+t*I)‖ ∧
      ‖F ((σ : ℂ)+t*I)‖ ≤ C*|t|^μ) (ν : ℝ) :
    HasVerticalOrder F σ ν ↔ μ ≤ ν := by
  have hμ : HasVerticalOrder F σ μ := by
    apply (hasVerticalOrder_iff_isBigO_abs_rpow ..).mpr
    refine isBigO_iff.mpr ⟨C, ?_⟩
    apply eventually_comap.mpr
    filter_upwards [eventually_ge_atTop T] with x hx
    intro t ht
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) μ)] using
      (h t (ht ▸ hx)).2
  refine ⟨?_, fun hν => hμ.mono hν⟩
  intro hν
  by_contra! hlt
  obtain ⟨D,hD⟩ := isBigO_iff.mp ((hasVerticalOrder_iff_isBigO_abs_rpow ..).mp hν)
  rw [eventually_comap, eventually_atTop] at hD
  obtain ⟨R,hR⟩ := hD
  have hlim : Tendsto (fun t : ℝ => D*t^(ν-μ)) atTop (nhds 0) := by
    simpa only [neg_sub, mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).const_mul D
  obtain ⟨t, ht, hs⟩ := ((eventually_ge_atTop (max 1 (max T R))).and (hlim.eventually_lt_const hc)).exists
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left ..).trans ht)
  have htT : T ≤ t := (le_max_left T R).trans ((le_max_right ..).trans ht)
  have htR : R ≤ t := (le_max_right T R).trans ((le_max_right ..).trans ht)
  have h1 := (h t (by simpa [abs_of_pos ht0] using htT)).1
  have h2 := hR |t| (by simpa [abs_of_pos ht0] using htR) t rfl
  rw [abs_of_pos ht0] at h1 h2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h2
  apply hs.not_ge
  rw [Real.rpow_sub ht0, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos ht0 μ)]
  exact h1.trans h2

/-- A positive lower comparison with the same nonnegative power as an upper comparison gives the exact vertical order. -/
theorem verticalOrder_eq_of_power_bounds {F : ℂ → ℂ} {σ μ T c C : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (h : ∀ t : ℝ, T ≤ |t| → c*|t|^μ ≤ ‖F ((σ : ℂ)+t*I)‖ ∧
      ‖F ((σ : ℂ)+t*I)‖ ≤ C*|t|^μ) : verticalOrder F σ = μ := by
  have he := hasVerticalOrder_iff_of_power_bounds hc h
  have hex := (he μ).mpr le_rfl
  exact le_antisymm (verticalOrder_le_of_hasVerticalOrder hμ hex)
    (le_csInf ⟨μ, hμ, hex⟩ (fun ν hν => (he ν).mp hν.2))

end AnalyticNumberTheory.DirichletSeries
