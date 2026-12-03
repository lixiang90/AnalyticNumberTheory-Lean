import AnalyticNumberTheory.RiemannZeta.HardyGammaAmplitude
import AnalyticNumberTheory.RiemannZeta.WeylStripInterpolation

/-! # A uniform eighth-power estimate for Hardy's normalized completion -/

noncomputable section

open Complex Real Set
open scoped ComplexConjugate

namespace AnalyticNumberTheory.RiemannZeta

private theorem upper_right_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ ∈ Icc (1 / 2 : ℝ) (5 / 4) → 2 ≤ t →
      ‖hardyCompletedZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * t ^ (1 / 8 : ℝ) := by
  obtain ⟨G, hG, hg⟩ := norm_hardyGammaFactor_strip (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)
  obtain ⟨W, hW, hw⟩ := riemannZeta_weyl_right_half_plane (ε := 1 / 16) (by norm_num)
  refine ⟨G * (2 * W + 9), by positivity, fun {σ t} hσ ht => ?_⟩
  let p := σ / 2 - 1 / 2
  let q := max (1 - σ) 0 / 3 + 1 / 16
  have ht₀ : 0 < t := by linarith
  have ht₁ : 1 ≤ t := by linarith
  have hσ₀ : 0 < σ := by linarith [hσ.1]
  have H : ‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤ G * t ^ p := hg hσ ht
  rw [hardyCompletedZeta_eq_gamma_mul_zeta (by simpa using hσ₀), norm_mul]
  rcases le_or_gt σ (9 / 8) with hlow | hhigh
  · have hq : 0 ≤ q := by dsimp only [q]; positivity
    have hexps : q ≤ 1 ∧ p + q ≤ 1 / 8 := by
      dsimp only [p, q]
      rcases le_or_gt σ 1 with h | h
      · rw [max_eq_left (by linarith)]
        constructor <;> linarith [hσ.1]
      · rw [max_eq_right (by linarith)]
        constructor <;> linarith
    have hs := hw (t := t) hσ.1 (by rwa [abs_of_pos ht₀])
    rw [abs_of_pos ht₀] at hs
    have hz : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (2 * W) * t ^ q := by
      apply hs.trans
      calc
        W * (t + 2) ^ q ≤ W * (2 * t) ^ q := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) (by linarith) hq) hW.le
        _ = W * 2 ^ q * t ^ q := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht₀.le]; ring
        _ ≤ _ := by
          rw [mul_comm (2 : ℝ) W]
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hexps.1).trans_eq (Real.rpow_one _)
    apply (mul_le_mul H hz (norm_nonneg _) (by positivity)).trans
    rw [show G * t ^ p * (2 * W * t ^ q) = G * (2 * W) * t ^ (p + q) by rw [Real.rpow_add ht₀ p q]; ring]
    exact mul_le_mul (by nlinarith only [hG]) (Real.rpow_le_rpow_of_exponent_le ht₁ hexps.2)
      (Real.rpow_nonneg ht₀.le _) (by positivity)
  · have hs : 1 < σ := by linarith
    have hz := (norm_riemannZeta_le_of_one_lt_re hs t).trans
      ((div_le_iff₀ (sub_pos.mpr hs)).mpr (by linarith : σ ≤ 9 * (σ - 1)))
    apply (mul_le_mul H hz (norm_nonneg _) (by positivity)).trans
    rw [mul_right_comm]
    exact mul_le_mul (by nlinarith only [hG, hW, mul_pos hG hW])
      (Real.rpow_le_rpow_of_exponent_le ht₁ (by dsimp [p]; linarith [hσ.2]))
      (Real.rpow_nonneg ht₀.le _) (by positivity)

/-- The normalized completion is O(t^(1/8)) uniformly for
-1/4≤Re s≤5/4 and t≥1. Reflection recovers the left half of the strip. -/
theorem norm_hardyCompletedZeta_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ ∈ Icc (-(1 / 4) : ℝ) (5 / 4) → 1 ≤ t →
      ‖hardyCompletedZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * t ^ (1 / 8 : ℝ) := by
  obtain ⟨C, hC, H⟩ := upper_right_strip
  let A := Icc (-(1 / 4) : ℝ) (5 / 4) ×ℂ Icc (1 : ℝ) 2
  have hK : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn hardyCompletedZeta A := by
    intro s hs
    apply (differentiableAt_hardyCompletedZeta ?_ ?_).continuousAt.continuousWithinAt
    all_goals rintro rfl; have h := hs.2.1; norm_num at h
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C M, hC.trans_le (le_max_left ..), fun {σ t} hσ ht => ?_⟩
  by_cases hlarge : 2 ≤ t
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C M) (Real.rpow_nonneg (by linarith) _))
    rcases le_or_gt (1 / 2) σ with h | h
    · exact H ⟨h, hσ.2⟩ hlarge
    · have he : (1 - σ : ℝ) + (t : ℂ) * I = 1 - conj ((σ : ℂ) + (t : ℂ) * I) := by
        push_cast; simp; ring
      have H' := H (σ := 1 - σ) ⟨by linarith, by linarith [hσ.1]⟩ hlarge
      rw [he, hardyCompletedZeta_reflection, Complex.norm_conj] at H'
      exact H'
  · have hm := hM ((σ : ℂ) + (t : ℂ) * I) (show (σ : ℂ) + (t : ℂ) * I ∈ A by
      change _ ∈ Icc _ _ ∧ _ ∈ Icc _ _
      simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
        using And.intro hσ (show t ∈ Icc 1 2 from ⟨ht, le_of_not_ge hlarge⟩))
    exact hm.trans ((le_max_right C M).trans (le_mul_of_one_le_right (hC.trans_le (le_max_left ..)).le
      (Real.one_le_rpow ht (by norm_num))))

end AnalyticNumberTheory.RiemannZeta
