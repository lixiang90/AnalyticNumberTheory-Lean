import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmStirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Continuous phase of Gamma in a bounded vertical strip -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The leading phase, with opposite constant terms at the two ends of the strip. -/
def gammaStripPhase (σ t : ℝ) : ℝ :=
  t * Real.log |t| - t + (σ-1/2) * (t/|t| * (Real.pi/2))

/-- The argument at a nonzero height, using the same formula for both signs. -/
theorem arg_add_mul_I_of_ne_zero (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ((σ:ℂ) + t*I).arg = t/|t| * (Real.pi/2) - Real.arctan (σ/t) := by
  rcases lt_or_gt_of_ne ht with h|h
  · rw [arg_add_mul_I_of_neg h, abs_of_neg h, div_neg, div_self ht]
    ring
  · rw [arg_add_mul_I_of_pos h, abs_of_pos h, div_self ht, one_mul]

/-- Exact logarithmic correction when the modulus is replaced by the absolute height. -/
theorem log_norm_add_mul_I_sub_log_abs (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Real.log ‖(σ:ℂ)+t*I‖ - Real.log |t| = Real.log (1+(σ/t)^2)/2 := by
  have hn : 0 < ‖(σ:ℂ)+t*I‖ :=
    norm_pos_iff.mpr (slitPlane_ne_zero (add_mul_I_mem_slitPlane σ ht))
  have h : ‖(σ:ℂ)+t*I‖^2 = |t|^2 * (1+(σ/t)^2) := by
    rw [← normSq_eq_norm_sq, normSq_apply, sq_abs]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    field_simp
    ring
  have he := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at he
  norm_num at he
  rw [Real.log_abs]
  linarith

/-- The error in the continuous phase separates into an arctangent, a logarithm
of a real ratio, and the imaginary part of the Stirling remainder. -/
theorem logGamma_im_sub_phase (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (logGamma ((σ:ℂ)+t*I)).im - gammaStripPhase σ t =
      -(σ-1/2) * Real.arctan (σ/t) + t * (Real.log (1+(σ/t)^2)/2) +
      (stirlingRemainder ((σ:ℂ)+t*I)).im := by
  have hc : ((1/2:ℂ) * log ((2*Real.pi:ℝ):ℂ)).im = 0 := by
    rw [← ofReal_log (by positivity)]
    simp [mul_im]
  rw [logGamma_eq_stirling (add_mul_I_mem_slitPlane σ ht), logGammaMain,
    add_im, sub_im, add_im, hc, mul_im, log_re, log_im, arg_add_mul_I_of_ne_zero σ ht,
    ← log_norm_add_mul_I_sub_log_abs σ ht, gammaStripPhase]
  simp
  ring

/-- An explicit constant for the error in the phase on the strip [a,b]. -/
def gammaStripPhaseConst (a b : ℝ) : ℝ :=
  let M := max |a| |b|
  (M + 1/2)*M + M^2/2 + (4*M^2+5)/12

/-- The continuous phase of Gamma is within C/|t| of its leading term uniformly
in any fixed strip, at all positive and negative heights of modulus at least one. -/
theorem abs_logGamma_im_sub_phase_le {a b σ t : ℝ} (hσ : σ ∈ Icc a b) (ht : 1 ≤ |t|) :
    |(logGamma ((σ:ℂ)+t*I)).im - gammaStripPhase σ t| ≤ gammaStripPhaseConst a b / |t| := by
  let M := max |a| |b|
  have hp : 0 < |t| := zero_lt_one.trans_le ht
  have hm : |σ| ≤ M := abs_le.mpr
    ⟨by unfold M; linarith [neg_abs_le a, le_max_left |a| |b|, hσ.1],
      by unfold M; linarith [le_abs_self b, le_max_right |a| |b|, hσ.2]⟩
  have hM := (abs_nonneg _).trans hm
  have ha : |-(σ-1/2)*Real.arctan (σ/t)| ≤ (M+1/2)*M/|t| := by
    have h1 : |σ-1/2| ≤ M+1/2 :=
      (abs_sub _ _).trans (add_le_add hm (abs_of_pos (by norm_num : (0:ℝ)<1/2)).le)
    have h2 : |Real.arctan (σ/t)| ≤ M/|t| := Real.abs_arctan_le_abs.trans (by
      rw [abs_div]; gcongr)
    rw [abs_mul, abs_neg, mul_div_assoc]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hl : |t * (Real.log (1+(σ/t)^2)/2)| ≤ M^2/2/|t| := by
    have h1 : 0 ≤ Real.log (1+(σ/t)^2) := Real.log_nonneg (by nlinarith)
    have h2 : Real.log (1+(σ/t)^2) ≤ (σ/t)^2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.log (1+(σ/t)^2)/2 by positivity)]
    calc
      _ ≤ |t| * ((σ/t)^2/2) := by gcongr
      _ = |σ|^2/2/|t| := by
        rw [div_pow, ← sq_abs t, sq_abs σ]
        field_simp
      _ ≤ _ := by gcongr
  have hr := (abs_im_le_norm _).trans (norm_stirlingRemainder_strip_le hσ ht)
  rw [logGamma_im_sub_phase σ (abs_pos.mp hp)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hl)) hr).trans ?_)
  dsimp only [gammaStripPhaseConst, M]
  exact le_of_eq (by ring)

end AnalyticNumberTheory.AnalyticTools.Gamma
