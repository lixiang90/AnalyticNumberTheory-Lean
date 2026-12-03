import AnalyticNumberTheory.DirichletSeries.LogPerronDifferenceBounds

/-! # Common integral majorants for all sharp Perron endpoints -/

noncomputable section
open Complex Real MeasureTheory
namespace AnalyticNumberTheory.DirichletSeries

/-- Absolute convergence of the original quadratic Perron trace at cutoff
one provides absolute convergence with the sharp weight at any transition H. -/
theorem integrable_sharpPerronWeight_mul_norm (F : ℂ → ℂ) {σ H : ℝ}
    (hσ : 0 < σ) (hH : 0 ≤ H) (hi : Integrable (logPerronTrace F σ 1)) :
    Integrable (fun t : ℝ => sharpPerronWeight σ H t*‖F ((σ : ℂ)+t*I)‖) := by
  let d (t : ℝ) := ‖(σ : ℂ)+t*I‖
  have hd (t : ℝ) : 0 < d t := norm_pos_iff.mpr fun h => hσ.ne' (by simpa using congrArg Complex.re h)
  have cd : Continuous d := by dsimp only [d]; fun_prop
  have he (t : ℝ) : sharpPerronWeight σ H t*‖F ((σ : ℂ)+t*I)‖ =
      min (d t) H * ‖logPerronTrace F σ 1 t‖ := by
    rw [norm_logPerronTrace,Real.log_one,mul_zero,Real.exp_zero,one_mul]
    change min (d t)⁻¹ (H/(d t)^2)*_ = min (d t) H*(_/(d t)^2)
    rw [show (d t)⁻¹ = d t/(d t)^2 by field_simp [(hd t).ne'],min_div_div_right (sq_nonneg _)]
    ring
  simp_rw [he]
  apply (hi.norm.const_mul H).mono' ((cd.min continuous_const).aestronglyMeasurable.mul hi.norm.aestronglyMeasurable)
  exact ae_of_all _ fun t => by
    change ‖min (d t) H * ‖logPerronTrace F σ 1 t‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (hd t).le hH) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

/-- The difference of two absolutely convergent Perron integrals is
bounded by a single integral independent of the sharp endpoint N ≤ X. -/
theorem norm_logPerronIntegral_half_step_le (F : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    {N X : ℕ} (hN : 1 ≤ N) (hNX : N ≤ X)
    (hi : Integrable (logPerronTrace F σ 1))
    (hn : Integrable (logPerronTrace F σ N)) (hy : Integrable (logPerronTrace F σ (N+1/2))) :
    ‖(logPerronIntegral F σ (N+1/2)-logPerronIntegral F σ N) /
      (Real.log (1+1/(2*(N : ℝ))) : ℂ)‖ ≤
      3*(X : ℝ)^σ * ∫ t : ℝ, sharpPerronWeight σ (2*X+1) t*‖F ((σ : ℂ)+t*I)‖ := by
  let l := (Real.log (1+1/(2*(N : ℝ))) : ℂ)
  let g (t : ℝ) := (logPerronTrace F σ (N+1/2) t-logPerronTrace F σ N t)/l
  let W (t : ℝ) := sharpPerronWeight σ (2*X+1) t*‖F ((σ : ℂ)+t*I)‖
  have hW : Integrable W := integrable_sharpPerronWeight_mul_norm F hσ (by positivity) hi
  have hdiv : (logPerronIntegral F σ (N+1/2)-logPerronIntegral F σ N)/l =
      (∫ t : ℝ, g t)/(2*Real.pi) := by
    dsimp only [g,logPerronIntegral]
    rw [integral_div,integral_sub hy hn]
    ring
  have hc : (N : ℝ)^σ ≤ (X : ℝ)^σ := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) hσ.le
  have hbound (t : ℝ) : ‖g t‖ ≤ (3*(X : ℝ)^σ)*W t := by
    apply (norm_logPerronTrace_half_step_le F hσ hσ' hN t).trans
    have hw := sharpPerronWeight_mono σ t (H := 2*N+1) (K := 2*X+1) (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hNX) 1)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ)≤3)) (norm_nonneg _)) hw
      (sharpPerronWeight_nonneg (by positivity) _ _) (by positivity)).trans_eq (by dsimp only [W];ring)
  change ‖(logPerronIntegral F σ (N+1/2)-logPerronIntegral F σ N)/l‖ ≤ _
  rw [hdiv,norm_div]
  have hp : 1 ≤ ‖(2*Real.pi : ℂ)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
    linarith only [Real.two_le_pi]
  apply (div_le_self (norm_nonneg _) hp).trans
  have h := norm_integral_le_of_norm_le (hW.const_mul (3*(X : ℝ)^σ)) (ae_of_all _ hbound)
  exact h.trans_eq (integral_const_mul ..)

end AnalyticNumberTheory.DirichletSeries
