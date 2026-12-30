import AnalyticNumberTheory.DirichletSeries.AbelMellin
import AnalyticNumberTheory.DirichletSeries.ExponentialRegion

/-! # Uniform convergence of ordinary Dirichlet sums beyond a growth line -/

noncomputable section
open Complex Filter Set
namespace AnalyticNumberTheory.DirichletSeries
open DirichletFrequency

variable {a : ℕ → ℂ} {s₀ : ℂ} {C α K H δ : ℝ}

/-- A power bound at an arbitrary base point bounds the ordinary abscissa. -/
theorem abscissaOfConvergence_le_of_power_bound
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α) :
    abscissaOfConvergence a ≤ ((s₀.re+α:ℝ):EReal) := by
  rw [← logarithmic_abscissa]
  exact abscissa_le_of_summatory_bound (logarithmic_summatory_bound h)

/-- Uniform convergence of ordinary Dirichlet series on an exponentially
widening region under a bound on the partial sums at one point. -/
theorem tendstoUniformlyOn_dirichletPartialSum_exponentialRegion
    (hC : 0 ≤ C) (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    TendstoUniformlyOn (fun N s => dirichletPartialSum a s N) (dirichletSum a) atTop
      (exponentialRegion s₀ K H ∩ {s : ℂ | s₀.re+α+δ ≤ s.re}) := by
  simpa only [logarithmic_partialSum,funext (logarithmic_sum a)] using
    tendstoUniformlyOn_exponentialRegion hC (logarithmic_summatory_bound h) hδ hK hH

/-- One point of convergence controls the ordinary sums uniformly on every
such region to the right with a fixed positive margin. -/
theorem DirichletConvergesAt.tendstoUniformlyOn_exponentialRegion
    (h : DirichletConvergesAt a s₀) (hδ : 0 < δ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    TendstoUniformlyOn (fun N s => dirichletPartialSum a s N) (dirichletSum a) atTop
      (exponentialRegion s₀ K H ∩ {s : ℂ | s₀.re+δ ≤ s.re}) := by
  obtain ⟨C,hC,hb⟩ := h.exists_bound
  simpa only [add_zero] using tendstoUniformlyOn_dirichletPartialSum_exponentialRegion
    (s₀ := s₀) (α := 0) (a := a) hC.le (fun x _ => by simpa using hb ⌊x⌋₊) hδ hK hH

end AnalyticNumberTheory.DirichletSeries
