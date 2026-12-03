import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BorelCaratheodory
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeCircles

/-! # Interpolating a holomorphic logarithm between two concentric disks -/

noncomputable section

open Complex Real Set Metric
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- A normalized logarithm on a zero-free disk has bounds from the real
logarithmic modulus on two disks. Borel–Carathéodory bounds the logarithm
at the inner and outer radii, and Hadamard interpolation bounds every
intermediate closed disk. -/
theorem exists_interpolated_log_on_ball {f : ℂ → ℂ} {z₀ : ℂ} {r₁ S r₃ R U V : ℝ}
    (hr₁ : 0 < r₁) (hrS : r₁ < S) (hSR : S ≤ R) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R)
    (hU : 0 < U) (hV : 0 < V) (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hn : ∀ z ∈ ball z₀ R, f z ≠ 0)
    (hu : ∀ z ∈ ball z₀ S, Real.log ‖f z / f z₀‖ ≤ U)
    (hv : ∀ z ∈ ball z₀ R, Real.log ‖f z / f z₀‖ ≤ V) :
    let M₁ := 2 * r₁ / (S - r₁) * U
    let M₃ := 2 * r₃ / (R - r₃) * V
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball z₀ R) ∧ h z₀ = 0 ∧
      (∀ z ∈ ball z₀ R, Complex.exp (h z) = f z / f z₀) ∧
      (∀ z ∈ ball z₀ R, deriv h z = logDeriv f z) ∧
      (∀ z ∈ closedBall z₀ r₁, ‖h z‖ ≤ M₁) ∧ (∀ z ∈ closedBall z₀ r₃, ‖h z‖ ≤ M₃) ∧
      ∀ {q : ℝ}, r₁ ≤ q → q ≤ r₃ → ∀ z ∈ closedBall z₀ q,
        ‖h z‖ ≤ M₁ ^ (1 - Real.log (q / r₁) / Real.log (r₃ / r₁)) *
          M₃ ^ (Real.log (q / r₁) / Real.log (r₃ / r₁)) := by
  intro M₁ M₃
  have hr₃ := hr₁.trans hr₁₃
  obtain ⟨h, hh, h₀, he, hd⟩ := exists_holomorphic_log_on_ball (hr₃.trans hr₃R) hf hn
  have hre {z : ℂ} (hz : z ∈ ball z₀ R) : Real.log ‖f z / f z₀‖ = (h z).re := by
    rw [← he z hz, Complex.norm_exp, Real.log_exp]
  have inner (z : ℂ) (hz : z ∈ closedBall z₀ r₁) : ‖h z‖ ≤ M₁ := by
    have hs := ball_subset_ball (x := z₀) hSR
    have H := borel_caratheodory_on_closedBall hr₁.le hrS hU.le (hh.mono hs)
      (fun w hw => (hre (hs hw)).symm.le.trans (hu w hw)) hz
    simpa only [h₀, norm_zero, mul_zero, add_zero] using H
  have outer (z : ℂ) (hz : z ∈ closedBall z₀ r₃) : ‖h z‖ ≤ M₃ := by
    have H := borel_caratheodory_on_closedBall hr₃.le hr₃R hV.le hh
      (fun w hw => (hre hw).symm.le.trans (hv w hw)) hz
    simpa only [h₀, norm_zero, mul_zero, add_zero] using H
  refine ⟨h, hh, h₀, he, hd, inner, outer, fun {q} hrq hqr z hz => ?_⟩
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₃ : 0 < M₃ := by dsimp [M₃]; positivity
  exact norm_le_three_circles_closedBall hr₁ hrq hqr hr₁₃ hr₃R hM₁ hM₃ hh
    (fun w hw => inner w (sphere_subset_closedBall hw)) (fun w hw => outer w (sphere_subset_closedBall hw)) hz

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
