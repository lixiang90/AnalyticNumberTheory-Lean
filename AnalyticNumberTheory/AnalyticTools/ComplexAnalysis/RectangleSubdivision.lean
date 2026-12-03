import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleIntegrals

/-! # Subdividing a contour by a vertical segment -/

noncomputable section

open Complex MeasureTheory Set

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Complex differentiability along a horizontal line gives continuity of its real parametrization. -/
theorem continuous_horizontal_of_differentiableAt (F : ℂ → ℂ) (y : ℝ)
    (hF : ∀ u : ℝ, DifferentiableAt ℂ F ((u : ℂ) + y*I)) :
    Continuous (fun u : ℝ => F ((u : ℂ) + y*I)) := by
  let p (u : ℝ) := (u : ℂ) + y*I
  have hP : Continuous p := Complex.continuous_ofReal.add continuous_const
  exact continuous_iff_continuousAt.mpr fun u =>
    ContinuousAt.comp (f := p) (g := F) (hF u).continuousAt hP.continuousAt

/-- Adjacent oriented rectangles have cancelling common vertical edges. The horizontal
integration limits can appear in any order. -/
theorem rectangleBoundary_add_adjacent_vertical (f : ℂ → ℂ) (a b c l u : ℝ)
    (hl : IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + l*I)) volume a b ∧
      IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + l*I)) volume b c)
    (hu : IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + u*I)) volume a b ∧
      IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + u*I)) volume b c) :
    rectangleBoundary f ⟨a,l⟩ ⟨b,u⟩ + rectangleBoundary f ⟨b,l⟩ ⟨c,u⟩ =
      rectangleBoundary f ⟨a,l⟩ ⟨c,u⟩ := by
  simp only [rectangleBoundary]
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.1 hl.2,
    ← intervalIntegral.integral_add_adjacent_intervals hu.1 hu.2]
  abel

/-- Moving the right boundary across a holomorphic strip preserves the contour
integral, even if the original rectangle contains singularities. -/
theorem rectangleBoundary_eq_of_holomorphic_right_strip (f : ℂ → ℂ) {a b c l u : ℝ}
    (hl : Continuous (fun σ : ℝ => f ((σ : ℂ) + l*I)))
    (hu : Continuous (fun σ : ℝ => f ((σ : ℂ) + u*I)))
    (hf : ∀ z : ℂ, z.re ∈ uIcc b c → z.im ∈ uIcc l u → DifferentiableAt ℂ f z) :
    rectangleBoundary f ⟨a,l⟩ ⟨c,u⟩ = rectangleBoundary f ⟨a,l⟩ ⟨b,u⟩ := by
  have hzero : rectangleBoundary f ⟨b,l⟩ ⟨c,u⟩ = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f _ _
      (fun z hz => (hf z hz.1 hz.2).differentiableWithinAt)
  have h := rectangleBoundary_add_adjacent_vertical f a b c l u
    ⟨hl.intervalIntegrable _ _, hl.intervalIntegrable _ _⟩
    ⟨hu.intervalIntegrable _ _, hu.intervalIntegrable _ _⟩
  simpa only [hzero, add_zero] using h.symm

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
