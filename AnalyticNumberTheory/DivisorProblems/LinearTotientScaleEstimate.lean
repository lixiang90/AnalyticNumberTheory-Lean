import AnalyticNumberTheory.DivisorProblems.LinearTotientProfileCutoff
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileTruncatedIntegrals
import AnalyticNumberTheory.AnalyticTools.Summation.TruncatedLogarithmicDilates

/-! # A two-cutoff estimate for the correction between the inverse-totient means -/

noncomputable section
open Real Finset MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.SieveMethods
namespace AnalyticNumberTheory.DivisorProblems

private theorem abs_boundary_term {x Y : ℝ} (hY : 1 ≤ Y) (hyx : Y ≤ x) (c : ℝ) :
    |(log x+c)*harmonicProfileDifference Y -
      (log Y*harmonicProfileDifference Y-quadraticHarmonicProfile Y) - 1| ≤
      (2*(2*log x+|c|)+1)/Y := by
  have hp := zero_lt_one.trans_le hY
  have hq : |quadraticHarmonicProfile Y - 1| ≤ 1/Y := by
    have he : quadraticHarmonicProfile Y - 1 = Y*quadraticHarmonicRemainder Y := by
      dsimp only [quadraticHarmonicProfile, quadraticHarmonicRemainder]
      field_simp
    rw [he, abs_mul, abs_of_pos hp]
    apply (mul_le_mul_of_nonneg_left (abs_quadraticHarmonicRemainder_le hp) hp.le).trans
    field_simp
    linarith
  have hl : |log x+c-log Y| ≤ 2*log x + |c| := by
    have h₁ := abs_sub (log x+c) (log Y)
    have h₂ := abs_add_le (log x) c
    rw [abs_of_nonneg (log_nonneg hY)] at h₁
    rw [abs_of_nonneg (log_nonneg (hY.trans hyx))] at h₂
    linarith only [h₁,h₂,log_le_log hp hyx]
  rw [show (log x+c)*harmonicProfileDifference Y -
      (log Y*harmonicProfileDifference Y-quadraticHarmonicProfile Y) - 1 =
      (log x+c-log Y)*harmonicProfileDifference Y + (quadraticHarmonicProfile Y-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul hl (abs_harmonicProfileDifference_le hp) (abs_nonneg _)
    (by linarith only [log_nonneg (hY.trans hyx), abs_nonneg c])) hq).trans_eq
  ring

/-- Clipping the profile at Y separates the small-scale Selberg error from
the boundary and the finitely many terms whose argument exceeds Y. -/
theorem totient_profile_two_cutoff {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hW : ∀ {v : ℝ}, 0 < v → |selbergDenominator v - log v - selbergDenominatorConstant| ≤ K*v^(-δ))
    {x Y : ℝ} (hY : 1 ≤ Y) (hyx : Y ≤ x) :
    |(∑' d : ℕ, reciprocalTotientWeight d * harmonicProfileDifference (x/d)) - 1| ≤
      4*reciprocalTotientMass*(1+log x)/Y + (K*x^(-δ))*(4*Y^δ/δ) +
        (2*(2*log x+|selbergDenominatorConstant|)+1)/Y := by
  let D := harmonicProfileDifferenceSlope
  let F := harmonicProfileDifference
  let w := fun d : ℕ => reciprocalTotientWeight d
  let U := ∑' d : ℕ, w d * F (x/d)
  let T := ∑' d : ℕ, w d * F (min (x/d) Y)
  let M := (log x+selbergDenominatorConstant)*F Y - (log Y*F Y-quadraticHarmonicProfile Y)
  have hp := zero_lt_one.trans_le hY
  have hx := hp.trans_le hyx
  have row (d : ℕ) : (∫ t in Set.Ioc 0 (min (x/d) Y), D t) = F (min (x/d) Y) := by
    by_cases h : d = 0
    · simp [h, min_eq_left hp.le, F, harmonicProfileDifference_of_lt_one (zero_lt_one : (0 : ℝ) < 1)]
    exact integral_harmonicProfileDifferenceSlope (lt_min (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))) hp)
  obtain ⟨hs, hc⟩ := totient_profile_clipping_error (hY.trans hyx) hY
  obtain ⟨hD,hL⟩ := harmonicProfileDifferenceSlope_integrable hp
  obtain ⟨hP,hI⟩ := harmonicProfileDifferenceSlope_power_moment hδ hp
  have H := abs_truncated_smoothed_logarithmic_mean (w := w) (D := D)
    reciprocalTotientWeight_nonneg (by simp [w]) hK
    (fun {v} hv => by rw [sum_reciprocalTotientWeight_eq_selbergDenominator]; exact hW hv)
    hD hL hP hx (hs.congr fun d => by rw [row])
  simp_rw [row] at H
  rw [show (∫ t in Set.Ioc 0 Y, D t) = F Y from integral_harmonicProfileDifferenceSlope hp,
    show (∫ t in Set.Ioc 0 Y, log t * D t) = _ from integral_log_mul_harmonicProfileDifferenceSlope hp] at H
  have hmid : |T-M| ≤ (K*x^(-δ))*(4*Y^δ/δ) :=
    H.trans (mul_le_mul_of_nonneg_left hI (mul_nonneg hK (Real.rpow_nonneg hx.le _)))
  change |U-T| ≤ _ at hc
  have hb : |M-1| ≤ (2*(2*log x+|selbergDenominatorConstant|)+1)/Y :=
    abs_boundary_term hY hyx _
  change |U-1| ≤ _
  linarith only [abs_sub_le U T 1, abs_sub_le T M 1, hc, hmid, hb]

end AnalyticNumberTheory.DivisorProblems
