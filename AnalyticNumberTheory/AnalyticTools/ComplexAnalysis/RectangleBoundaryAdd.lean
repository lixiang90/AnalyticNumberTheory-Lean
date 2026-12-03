import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleIntegrals

/-! # Linearity of a rectangular contour with singularities in its interior -/

noncomputable section

open Complex Set MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The rectangular boundary integral is additive when both functions are continuous
at each boundary point. The functions may have poles inside the rectangle. -/
theorem rectangleBoundary_add_on_edges {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f g : ℂ → ℂ}
    (hf : ∀ z ∈ Icc a b ×ℂ Icc c d, z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d → ContinuousAt f z)
    (hg : ∀ z ∈ Icc a b ×ℂ Icc c d, z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d → ContinuousAt g z) :
    rectangleBoundary (fun z => f z+g z) ⟨a,c⟩ ⟨b,d⟩ =
      rectangleBoundary f ⟨a,c⟩ ⟨b,d⟩ + rectangleBoundary g ⟨a,c⟩ ⟨b,d⟩ := by
  have hi (F : ℂ → ℂ) (hF : ∀ z ∈ Icc a b ×ℂ Icc c d,
      z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d → ContinuousAt F z) :
      (∀ y : ℝ, y=c ∨ y=d → IntervalIntegrable (fun x : ℝ => F ((x : ℂ)+y*I)) volume a b) ∧
      (∀ x : ℝ, x=a ∨ x=b → IntervalIntegrable (fun y : ℝ => F ((x : ℂ)+y*I)) volume c d) := by
    constructor
    · intro y hy
      apply ContinuousOn.intervalIntegrable
      intro x hx
      have hx' : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
      have hy' : y ∈ Icc c d := by rcases hy with rfl|rfl <;> simp [hcd]
      have H := hF ((x : ℂ)+y*I) (by change ((x : ℂ)+y*I).re ∈ Icc a b ∧ ((x : ℂ)+y*I).im ∈ Icc c d; simpa using And.intro hx' hy') (by simp; tauto)
      exact (H.comp (f:=fun u : ℝ => (u : ℂ)+y*I) (by fun_prop)).continuousWithinAt
    · intro x hx
      apply ContinuousOn.intervalIntegrable
      intro y hy
      have hy' : y ∈ Icc c d := by simpa [uIcc_of_le hcd] using hy
      have hx' : x ∈ Icc a b := by rcases hx with rfl|rfl <;> simp [hab]
      have H := hF ((x : ℂ)+y*I) (by change ((x : ℂ)+y*I).re ∈ Icc a b ∧ ((x : ℂ)+y*I).im ∈ Icc c d; simpa using And.intro hx' hy') (by simp; tauto)
      exact (H.comp (f:=fun u : ℝ => (x : ℂ)+u*I) (by fun_prop)).continuousWithinAt
  obtain ⟨fh,fv⟩ := hi f hf
  obtain ⟨gh,gv⟩ := hi g hg
  dsimp only [rectangleBoundary]
  rw [intervalIntegral.integral_add (fh c (.inl rfl)) (gh c (.inl rfl)),
    intervalIntegral.integral_add (fh d (.inr rfl)) (gh d (.inr rfl)),
    intervalIntegral.integral_add (fv b (.inr rfl)) (gv b (.inr rfl)),
    intervalIntegral.integral_add (fv a (.inl rfl)) (gv a (.inl rfl))]
  ring

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
