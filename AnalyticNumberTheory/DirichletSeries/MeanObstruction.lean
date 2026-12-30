import AnalyticNumberTheory.DirichletSeries.OrdinaryKronecker

/-! # Nonzero asymptotic means obstruct ordered convergence -/

noncomputable section
open Complex Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s : ℂ}

/-- A nonzero limit for the norm of the coefficient sum divided by a positive
power of x excludes ordered convergence on the corresponding closed left half-plane. -/
theorem lt_re_of_tendsto_norm_coeffPartialSum_div_rpow {α c : ℝ} (hα : 0 < α) (hc : c ≠ 0)
    (hmean : Tendsto (fun x : ℝ => ‖coeffPartialSum a ⌊x⌋₊‖ / x ^ α) atTop (𝓝 c))
    (h : DirichletConvergesAt a s) : α < s.re := by
  by_contra! hs
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℂ, z.re = α ∧ DirichletConvergesAt a z := by
    rcases hs.eq_or_lt with he|hl
    · exact ⟨s,he,h⟩
    · exact ⟨α,ofReal_re _,dirichletConvergesAt_of_re_lt_re h (by simpa using hl)⟩
  have ht := hz'.tendsto_coeffPartialSum_div_rpow (by rwa [hz])
  rw [hz] at ht
  exact hc (tendsto_nhds_unique hmean ht)

/-- If the coefficients have a nonzero complex mean then convergence
anywhere on the line Re(s) = 1, even conditional convergence, is impossible. -/
theorem one_lt_re_of_tendsto_coeffPartialSum_div {c : ℂ} (hc : c ≠ 0)
    (hmean : Tendsto (fun x : ℝ => coeffPartialSum a ⌊x⌋₊ / (x : ℂ)) atTop (𝓝 c))
    (h : DirichletConvergesAt a s) : 1 < s.re := by
  refine lt_re_of_tendsto_norm_coeffPartialSum_div_rpow zero_lt_one
    (norm_ne_zero_iff.mpr hc) ?_ h
  apply hmean.norm.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [norm_div,norm_real,Real.norm_of_nonneg hx,Real.rpow_one]

end AnalyticNumberTheory.DirichletSeries
