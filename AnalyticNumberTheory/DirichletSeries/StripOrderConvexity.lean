import AnalyticNumberTheory.DirichletSeries.VerticalOrder
import Mathlib.Analysis.Convex.Slope

/-! # Global convexity of the vertical order of an entire function -/

open Complex Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletSeries

/-- Polynomial growth on each fixed closed strip gives a convex order function on the whole real line. -/
theorem convexOn_verticalOrder_of_strip_power {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ a b : ℝ, a < b → ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      ∀ s : ℂ, s.re ∈ Icc a b → ‖F s‖ ≤ A*(|s.im|+2)^M) :
    ConvexOn ℝ univ (verticalOrder F) := by
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ hxy hyz
  have hxz := hxy.trans hyz
  obtain ⟨A,M,hA,hM,H⟩ := h x z hxz
  have hfin (σ : ℝ) (hσ : σ ∈ Icc x z) : HasPolyVerticalGrowth F σ M := by
    refine ⟨A,hA,fun t => ?_⟩
    simpa only [add_im, ofReal_im, zero_add, mul_I_im, ofReal_re] using
      H ((σ : ℂ)+t*I) (by simpa using hσ)
  have hi := verticalOrder_le_linearInterp_of_poly hxz
    (show DiffContOnCl ℂ F (verticalStripOpen x z) from ⟨hF.differentiableOn, hF.continuous.continuousOn⟩)
    hA (fun w hw => H w ⟨hw.1.le,hw.2.le⟩)
    ⟨M,hM,(hfin x ⟨le_rfl,hxz.le⟩).hasVerticalOrder⟩
    ⟨M,hM,(hfin z ⟨hxz.le,le_rfl⟩).hasVerticalOrder⟩ (σ := y) ⟨hxy.le,hyz.le⟩
  rw [linearInterp, ← add_div] at hi
  have hineq := (le_div_iff₀ (sub_pos.mpr hxz)).mp hi
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  linarith only [hineq]

end AnalyticNumberTheory.DirichletSeries
