import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeCirclesWeights

/-! # Attainment and vanishing of the circle maximum -/

noncomputable section
open Metric
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {c : ℂ} {r₁ r r₂ : ℝ}

/-- On a nonempty circle, the supremum of the norm of a continuous function is attained. -/
theorem exists_norm_eq_circleMax {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hr : 0 ≤ r) (hc : ContinuousOn f (sphere c r)) :
    ∃ z : ℂ, ‖z-c‖ = r ∧ ‖f z‖ = circleMax f c r := by
  obtain ⟨z,hz,he,_⟩ := (isCompact_sphere c r).exists_sSup_image_eq_and_ge
    (NormedSpace.sphere_nonempty.mpr hr) (f := norm ∘ f) hc.norm
  exact ⟨z,by simpa [mem_sphere, dist_eq_norm] using hz,he.symm⟩

/-- Restrict a continuous function on a closed annulus to any of its concentric circles. -/
theorem continuousOn_sphere_of_annulus {E : Type*} [TopologicalSpace E] {f : ℂ → E}
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hl : r₁ ≤ r) (hr : r ≤ r₂) : ContinuousOn f (sphere c r) := by
  apply hc.mono
  intro z hz
  rw [mem_sphere, dist_eq_norm] at hz
  exact ⟨hl.trans hz.ge, hz.le.trans hr⟩

variable {f : ℂ → ℂ}

/-- A Laurent monomial on a closed annulus has circle maximum equal to its radial power law. -/
theorem circleMax_eq_of_eq_zpow (hr₁ : 0 < r₁) (hl : r₁ ≤ r) (hr : r ≤ r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    {A : ℂ} {n : ℤ} (hf : ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ → f z = A * (z-c)^n) :
    circleMax f c r = ‖A‖ * r^n := by
  obtain ⟨z,hz,he⟩ := exists_norm_eq_circleMax (hr₁.le.trans hl)
    (continuousOn_sphere_of_annulus hc hl hr)
  rw [← he, hf z (hl.trans hz.ge) (hz.le.trans hr), norm_mul, norm_zpow, hz]

/-- Vanishing of the maximum on either boundary circle forces the function to vanish on
the entire closed annulus. No analytic continuation across a boundary circle is needed. -/
theorem eq_zero_on_annulus_of_circleMax_eq_zero (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂})
    (hzero : circleMax f c r₁ = 0 ∨ circleMax f c r₂ = 0) :
    ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ → f z = 0 := by
  have hc₁ := continuousOn_sphere_of_annulus hc le_rfl hr₁₂.le
  have hc₂ := continuousOn_sphere_of_annulus hc hr₁₂.le le_rfl
  have hb (z : ℂ) (hl : r₁ < ‖z-c‖) (hr : ‖z-c‖ < r₂) :
      ‖f z‖ ≤ 0 * Real.exp (0 * Real.log ‖z-c‖) := by
    rw [zero_mul]
    have ht := three_circles_weight_mem_Ioo hr₁ hl hr
    refine (hadamard_three_circles_pointwise hr₁ hr₁₂ hc hd
      (fun _ hw => norm_le_circleMax hc₁ hw) (fun _ hw => norm_le_circleMax hc₂ hw)
      hl.le hr.le).trans ?_
    rcases hzero with h|h
    · rw [h, Real.zero_rpow (sub_pos.mpr ht.2).ne', zero_mul]
    · rw [h, Real.zero_rpow ht.1.ne', mul_zero]
  obtain ⟨s,hs,hs'⟩ := exists_between hr₁₂
  obtain ⟨u,hu,_⟩ := exists_norm_eq_circleMax (hr₁.trans hs).le
    (continuousOn_sphere_of_annulus hc hs.le hs'.le)
  have hu₁ := hs.trans_eq hu.symm
  have hu₂ := hu.trans_lt hs'
  have he := (hb u hu₁ hu₂).antisymm (by rw [zero_mul]; exact norm_nonneg _)
  obtain ⟨A,n,hA,_,hf⟩ := eq_zpow_of_annulus_contact hr₁ hr₁₂ hc hd hb hu₁ hu₂ he
  intro z hz₁ hz₂
  rw [hf z hz₁ hz₂, norm_eq_zero.mp hA, zero_mul]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
