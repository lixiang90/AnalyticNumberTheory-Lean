import AnalyticNumberTheory.DirichletSeries.CahenAbsolute

/-! # Coefficient norms and necessary convergence tests for ordinary Dirichlet series -/

open Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletSeries

/-- Successive terms of an ordered convergent ordinary Dirichlet series tend to zero. -/
theorem DirichletConvergesAt.tendsto_succ_term {a : ℕ → ℂ} {s : ℂ} (h : DirichletConvergesAt a s) :
    Tendsto (fun n : ℕ => LSeries.term a s (n+1)) atTop (𝓝 0) := by
  have H := (h.tendsto.comp (tendsto_add_atTop_nat 1)).sub h.tendsto
  simpa only [Function.comp_apply, dirichletPartialSum_succ, add_sub_cancel_left, sub_self] using H

/-- For ordinary Dirichlet series the absolute abscissa is the ordered abscissa of the coefficient norms. -/
theorem abscissaOfAbsConv_eq_abscissaOfConvergence_norm (a : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv a = abscissaOfConvergence (fun n => (‖a n‖ : ℂ)) := by
  rw [← DirichletFrequency.logarithmic_absoluteAbscissa,
    DirichletFrequency.absoluteAbscissa_eq_abscissa_norm, ← DirichletFrequency.logarithmic_abscissa]

end AnalyticNumberTheory.DirichletSeries
