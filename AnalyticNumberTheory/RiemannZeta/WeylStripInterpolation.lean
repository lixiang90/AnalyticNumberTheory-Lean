import AnalyticNumberTheory.RiemannZeta.HurwitzWeyl
import AnalyticNumberTheory.RiemannZeta.PoleAndBounds

/-! # Weyl's subconvexity estimate across the right half of the critical strip -/

noncomputable section

open Complex Real Set
open scoped ComplexConjugate
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.RiemannZeta

private theorem log_majorant {ε t : ℝ} (hε : 0 < ε) (ht : 2 ≤ t) :
    1 + Real.log (t + 2) ≤ (1 + ε⁻¹) * (t + 2) ^ ε := by
  have h₁ := Real.one_le_rpow (by linarith : 1 ≤ t + 2) hε.le
  have h₂ := Real.log_le_rpow_div (by linarith : 0 ≤ t + 2) hε
  rw [div_eq_mul_inv] at h₂
  linarith only [h₁, h₂]

private theorem rough_upper_strip : ∃ K : ℝ, 0 < K ∧ ∀ {σ t : ℝ},
    σ ∈ Icc (1 / 2 : ℝ) 1 → 2 ≤ t → ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K * (t + 2) := by
  obtain ⟨K, hK, hconv⟩ := norm_riemannZeta_critical_strip_le (ε := 1 / 2) (by norm_num)
  refine ⟨K, hK, fun {σ t} hσ ht => ?_⟩
  ·
    have habs : |t| = t := abs_of_nonneg (by linarith)
    have H := hconv (σ := σ) (t := t) ⟨by linarith [hσ.1], hσ.2⟩ (by rw [habs]; linarith)
    rw [habs] at H
    apply H.trans
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t + 2)
      (by linarith [hσ.1] : (1 - σ) / 2 + 1 / 2 ≤ 1)).trans_eq (Real.rpow_one _)) hK.le

private theorem holo_upper_strip : DiffContOnCl ℂ riemannZeta (upperHalfStripOpen (1 / 2) 1 2) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_upperHalfStripOpen (by norm_num : (1 / 2 : ℝ) < 1)]
    intro z hz
    apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
    rintro rfl
    have ht := hz.2.2
    norm_num at ht

private theorem weyl_left_edge {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, ∀ t : ℝ, 2 ≤ t →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ L * (t + 2) ^ (1 / 6 + ε) := by
  obtain ⟨W, hW, hweyl⟩ := riemannZeta_weyl_bound
  obtain ⟨K, hK, rough⟩ := rough_upper_strip
  refine ⟨W * (1 + ε⁻¹) + K * (2 * π + 2), fun t ht => ?_⟩
  ·
    have ht₀ : 0 < t := by linarith
    have hbase : 1 ≤ t + 2 := by linarith
    by_cases hlarge : 2 * π ≤ t
    · have H := hweyl (t := t) (by rwa [abs_of_pos ht₀])
      rw [abs_of_pos ht₀] at H
      have hp := Real.rpow_le_rpow ht₀.le (by linarith : t ≤ t + 2) (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have hl : 1 + Real.log t ≤ (1 + ε⁻¹) * (t + 2) ^ ε := by
        linarith only [log_majorant hε ht, Real.log_le_log ht₀ (show t ≤ t + 2 by linarith)]
      calc
        _ ≤ W * t ^ (1 / 6 : ℝ) * (1 + Real.log t) := H
        _ ≤ W * (t + 2) ^ (1 / 6 : ℝ) * ((1 + ε⁻¹) * (t + 2) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp hW.le) hl
            (by linarith [Real.log_nonneg (show 1 ≤ t by linarith)]) (by positivity)
        _ = W * (1 + ε⁻¹) * (t + 2) ^ (1 / 6 + ε) := by rw [Real.rpow_add (by linarith : 0 < t + 2)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_pos hK (show 0 < 2 * π + 2 by positivity)]) (by positivity)
    · have H := rough (σ := 1 / 2) (by constructor <;> norm_num) ht
      push_cast at H
      apply H.trans
      have hsmall := mul_le_mul_of_nonneg_left (by linarith : t + 2 ≤ 2 * π + 2) hK.le
      exact hsmall.trans ((le_add_of_nonneg_left (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hbase (by linarith))))

private theorem positive_height_weyl_strip {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc (1 / 2 : ℝ) 1, ∀ t : ℝ, 2 ≤ t →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (t + 2) ^ ((1 - σ) / 3 + ε) := by
  obtain ⟨L, hleft⟩ := weyl_left_edge hε
  obtain ⟨K, hK, rough⟩ := rough_upper_strip
  obtain ⟨D, hD, hline⟩ := norm_riemannZeta_re_ge_one_le
  have hright (t : ℝ) (ht : 2 ≤ t) :
      ‖riemannZeta ((1 : ℂ) + (t : ℂ) * I)‖ ≤
        (D * (1 + ε⁻¹)) * (t + 2) ^ ε := by
    have H := hline (σ := 1) (t := t) le_rfl (by rwa [abs_of_nonneg (by linarith : 0 ≤ t)])
    simp only [Complex.ofReal_one, abs_of_nonneg (by linarith : 0 ≤ t)] at H
    exact H.trans (by rw [mul_assoc]; gcongr; linarith only [log_majorant hε ht])
  obtain ⟨C, hC, H⟩ := phragmen_lindelof_upper_half_strip_poly (f := riemannZeta)
    (σ₁ := 1 / 2) (σ₂ := 1) (t₀ := 2) (A := 2 * K) (B := 1) (c := 1)
    (α₁ := 1 / 6 + ε) (α₂ := ε) (C₁ := L)
    (C₂ := D * (1 + ε⁻¹)) (by norm_num) (by norm_num) holo_upper_strip (by positivity)
    (by norm_num <;> linarith [Real.two_le_pi]) (by
      intro z hz
      have h : z.im + 2 ≤ 2 * Real.exp (Real.exp z.im) := by
        have h₁ := Real.add_one_le_exp z.im
        have h₂ := Real.add_one_le_exp (Real.exp z.im)
        linarith [Real.exp_pos z.im]
      have H := rough (σ := z.re) ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.le
      rw [Complex.re_add_im] at H
      simp only [one_mul]
      calc
        _ ≤ K * (z.im + 2) := H
        _ ≤ K * (2 * Real.exp (Real.exp z.im)) := mul_le_mul_of_nonneg_left h hK.le
        _ = _ := by ring) (by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hleft)
          (by simpa only [Complex.ofReal_one] using hright)
  refine ⟨C, hC, fun σ hσ t ht => ?_⟩
  simpa only [show linearInterp (1 / 2) 1 (1 / 6 + ε) ε σ = (1 - σ) / 3 + ε by
    unfold linearInterp; ring] using H σ hσ t ht

/-- Interpolating Weyl's bound on Re s=1/2 with logarithmic growth on Re s=1
gives the exponent (1-σ)/3+ε, uniformly in the closed half-strip and for
both signs of the ordinate. -/
theorem riemannZeta_weyl_strip_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ ∈ Icc (1 / 2 : ℝ) 1 → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ ((1 - σ) / 3 + ε) := by
  obtain ⟨C, hC, H⟩ := positive_height_weyl_strip hε
  refine ⟨C + 1, by positivity, fun {σ t} hσ ht => ?_⟩
  have h := H σ hσ |t| ht
  have heq : ‖riemannZeta ((σ : ℂ) + (|t| : ℝ) * I)‖ = ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ := by
    rcases le_or_gt 0 t with ht₀ | ht₀
    · rw [abs_of_nonneg ht₀]
    · rw [abs_of_neg ht₀, Complex.ofReal_neg, show (σ : ℂ) + -(t : ℂ) * I =
        conj ((σ : ℂ) + (t : ℂ) * I) by simp, riemannZeta_conj, Complex.norm_conj]
  rw [heq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Uniform Weyl interpolation to the right of the critical line. For σ≥1
the positive part of 1-σ vanishes and logarithmic growth suffices. -/
theorem riemannZeta_weyl_right_half_plane {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, 1 / 2 ≤ σ → 2 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * (|t| + 2) ^ (max (1 - σ) 0 / 3 + ε) := by
  obtain ⟨W, hW, hw⟩ := riemannZeta_weyl_strip_bound hε
  obtain ⟨D, hD, hd⟩ := norm_riemannZeta_re_ge_one_le
  refine ⟨max W (D / ε), hW.trans_le (le_max_left ..), fun {σ t} hσ ht => ?_⟩
  rcases le_or_gt σ 1 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact (hw ⟨hσ, h⟩ ht).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · rw [max_eq_right (sub_nonpos.mpr h.le), zero_div, zero_add]
    calc
      _ ≤ D * Real.log (|t| + 2) := hd h.le ht
      _ ≤ D * ((|t| + 2) ^ ε / ε) := mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div (by positivity) hε) hD.le
      _ = (D / ε) * (|t| + 2) ^ ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end AnalyticNumberTheory.RiemannZeta
