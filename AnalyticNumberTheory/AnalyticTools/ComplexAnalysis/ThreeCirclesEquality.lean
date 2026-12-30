import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CircleMaxEquality

/-! # Equality and strict inequality in Hadamard's three-circles theorem -/

noncomputable section
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c : ℂ} {r₁ r r₂ : ℝ}

/-- Equality at one intermediate radius in the three-circles theorem holds precisely for
a Laurent monomial on the closed annulus. A zero coefficient includes the zero function. -/
theorem hadamard_three_circles_eq_iff (hr₁ : 0 < r₁) (hl : r₁ < r) (hr : r < r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂}) :
    circleMax f c r = (circleMax f c r₁) ^ (1 - Real.log (r/r₁) / Real.log (r₂/r₁)) *
      (circleMax f c r₂) ^ (Real.log (r/r₁) / Real.log (r₂/r₁)) ↔
    ∃ (A : ℂ) (n : ℤ), ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ → f z = A * (z-c)^n := by
  have hr₁₂ := hl.trans hr
  constructor
  · intro he
    by_cases hz : circleMax f c r₁ = 0 ∨ circleMax f c r₂ = 0
    · refine ⟨0,0,fun z hz₁ hz₂ => ?_⟩
      rw [zero_mul]
      exact eq_zero_on_annulus_of_circleMax_eq_zero hr₁ hr₁₂ hc hd hz z hz₁ hz₂
    have hP := (circleMax_nonneg f c r₁).lt_of_ne (Ne.symm (not_or.mp hz).1)
    have hQ := (circleMax_nonneg f c r₂).lt_of_ne (Ne.symm (not_or.mp hz).2)
    obtain ⟨u,hu,hmax⟩ := exists_norm_eq_circleMax (hr₁.trans hl).le
      (continuousOn_sphere_of_annulus hc hl.le hr.le)
    have hc₁ := continuousOn_sphere_of_annulus hc le_rfl hr₁₂.le
    have hc₂ := continuousOn_sphere_of_annulus hc hr₁₂.le le_rfl
    obtain ⟨A,n,_,_,hf⟩ := hadamard_three_circles_pointwise_eq hr₁ hr₁₂ hc hd hP hQ
      (fun _ hw => norm_le_circleMax hc₁ hw) (fun _ hw => norm_le_circleMax hc₂ hw)
      (hl.trans_eq hu.symm) (hu.trans_lt hr) (by rw [hu, hmax, he])
    exact ⟨A,n,hf⟩
  · rintro ⟨A,n,hf⟩
    apply (three_circles_weights_eq_iff hr₁ hl hr (circleMax_nonneg ..)
      (circleMax_nonneg ..) (circleMax_nonneg ..)).mp
    rw [circleMax_eq_of_eq_zpow hr₁ hl.le hr.le hc hf,
      circleMax_eq_of_eq_zpow hr₁ le_rfl hr₁₂.le hc hf,
      circleMax_eq_of_eq_zpow hr₁ hr₁₂.le le_rfl hc hf]
    exact mul_zpow_three_circles_eq hr₁ hl hr (norm_nonneg A) n

/-- Product-of-powers version of the equality criterion, without positivity conditions
on any of the three circle maxima. -/
theorem hadamard_three_circles_rpow_eq_iff (hr₁ : 0 < r₁) (hl : r₁ < r) (hr : r < r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂}) :
    (circleMax f c r) ^ Real.log (r₂/r₁) =
      (circleMax f c r₁) ^ Real.log (r₂/r) * (circleMax f c r₂) ^ Real.log (r/r₁) ↔
    ∃ (A : ℂ) (n : ℤ), ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ → f z = A * (z-c)^n :=
  (three_circles_weights_eq_iff hr₁ hl hr (circleMax_nonneg ..) (circleMax_nonneg ..)
    (circleMax_nonneg ..)).trans (hadamard_three_circles_eq_iff hr₁ hl hr hc hd)

/-- The three-circles inequality is strict at every intermediate radius unless the
function is a single Laurent monomial, including the zero function. -/
theorem hadamard_three_circles_strict (hr₁ : 0 < r₁) (hl : r₁ < r) (hr : r < r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂})
    (hne : ¬ ∃ (A : ℂ) (n : ℤ), ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ →
      f z = A * (z-c)^n) :
    circleMax f c r < (circleMax f c r₁) ^ (1 - Real.log (r/r₁) / Real.log (r₂/r₁)) *
      (circleMax f c r₂) ^ (Real.log (r/r₁) / Real.log (r₂/r₁)) :=
  (hadamard_three_circles hr₁ hl.le hr.le (hl.trans hr) hc hd).lt_of_ne
    (mt (hadamard_three_circles_eq_iff hr₁ hl hr hc hd).mp hne)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
