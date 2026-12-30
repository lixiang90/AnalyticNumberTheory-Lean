import AnalyticNumberTheory.DirichletSeries.Kronecker
import AnalyticNumberTheory.DirichletSeries.OrdinaryAbel

/-! # Necessary growth estimates for ordinary Dirichlet partial sums -/

noncomputable section
open Complex Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s s₀ : ℂ}

/-- Convergence at s forces the partial sums at any point s₀ strictly to its
left to be little-o of x raised to the difference of real parts. -/
theorem DirichletConvergesAt.tendsto_partialSum_div_rpow
    (h : DirichletConvergesAt a s) (hs : s₀.re < s.re) :
    Tendsto (fun x : ℝ => ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ / x^(s.re-s₀.re)) atTop (𝓝 0) := by
  have hc := (DirichletFrequency.logarithmic_convergesAt a s).mpr h
  have ht := (hc.tendsto_summatory_div_exp (z := s-s₀) (by simpa using sub_pos.mpr hs)).comp
    Real.tendsto_log_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp only [Function.comp_apply]
  rw [sub_sub_cancel,DirichletFrequency.logarithmic_summatory_log a s₀ hx,sub_re,
    mul_comm (s.re-s₀.re),Real.exp_mul,Real.exp_log hx]

/-- When Re s is positive, this gives the corresponding little-o estimate for
the unweighted sums of the coefficients. -/
theorem DirichletConvergesAt.tendsto_coeffPartialSum_div_rpow
    (h : DirichletConvergesAt a s) (hs : 0 < s.re) :
    Tendsto (fun x : ℝ => ‖coeffPartialSum a ⌊x⌋₊‖ / x^s.re) atTop (𝓝 0) := by
  simpa only [coeffPartialSum_eq_dirichletPartialSum_zero,zero_re,sub_zero] using
    h.tendsto_partialSum_div_rpow (s₀ := 0) hs

end AnalyticNumberTheory.DirichletSeries
