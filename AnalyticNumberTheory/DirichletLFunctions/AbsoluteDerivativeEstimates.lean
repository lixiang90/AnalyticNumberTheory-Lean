import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion
import Mathlib.Analysis.Complex.Liouville

/-! # All-order L-derivative estimates in the half-plane of absolute convergence -/

open Complex Metric

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Uniform absolute-convergence bound for the kth ordinary derivative, with explicit dependence on k and Re(s)−1. -/
theorem norm_iteratedDeriv_LFunction_absolute {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hσ : 1 < s.re) :
    ‖iteratedDeriv k χ.LFunction s‖ ≤
      (2 : ℝ)^(k+1)*(k.factorial : ℝ)*s.re/(s.re-1)^(k+1) := by
  let r := (s.re-1)/2
  have hr : 0 < r := half_pos (sub_pos.mpr hσ)
  have hball (z : ℂ) (hz : z ∈ closedBall s r) : 1+r ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z-s)).trans (show ‖z-s‖ ≤ r by simpa [dist_eq_norm] using mem_closedBall.mp hz)
    rw [sub_re, abs_le] at h
    dsimp [r] at *
    linarith [h.1]
  have hd (z : ℂ) (hz : z ∈ closedBall s r) : DifferentiableAt ℂ χ.LFunction z := by
    apply χ.differentiableAt_LFunction z (.inl ?_)
    intro he
    have hh := hball z hz
    rw [he, one_re] at hh
    linarith
  have hf : DiffContOnCl ℂ χ.LFunction (ball s r) :=
    ⟨fun z hz => (hd z (ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz => (hd z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  have hb (z : ℂ) (hz : z ∈ sphere s r) : ‖χ.LFunction z‖ ≤ 1+1/r := by
    have hz' := hball z (sphere_subset_closedBall hz)
    apply (norm_LFunction_le_one_add_inv χ (by linarith : 1 < z.re)).trans
    exact add_le_add_right (one_div_le_one_div_of_le hr (by linarith)) 1
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf hb
  apply H.trans
  have hne := (sub_pos.mpr hσ).ne'
  calc
    _ = (2:ℝ)^k*(k.factorial : ℝ)*(s.re+1)/(s.re-1)^(k+1) := by
      dsimp [r]
      rw [pow_succ (s.re-1), div_pow]
      field_simp [hne]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (sub_pos.mpr hσ).le _)
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hσ.le (show 0 ≤ (2:ℝ)^k*(k.factorial:ℝ) by positivity)]

end AnalyticNumberTheory.DirichletLFunctions
