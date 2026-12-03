import AnalyticNumberTheory.AnalyticTools.ComplexPowerIncrements
import AnalyticNumberTheory.AnalyticTools.LogarithmicCutoffIntegral
import AnalyticNumberTheory.DirichletSeries.LinearRieszContour

/-! # A logarithmic majorant for the unit difference of the Riesz kernel -/

noncomputable section

open Complex Real Set MeasureTheory Filter
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.DirichletSeries

private theorem ordinate_le_norm {s : ℂ} (hs : 1 / 2 ≤ s.re) : |s.im| + 2 ≤ 5 * ‖s‖ := by
  linarith [Complex.abs_im_le_norm s, Complex.re_le_norm s]

/-- For logarithmically growing data the differenced kernel is controlled
by a single integrable weight, uniformly for 1/2 ≤ Re(s) ≤ 2. -/
theorem norm_unitDifferenceRieszIntegrand_le_logarithmicCutoffWeight {G : ℂ → ℂ} {x D : ℝ} {s : ℂ}
    (hx : 1 ≤ x) (hσ : s.re ∈ Icc (1 / 2 : ℝ) 2) (hD : 0 ≤ D)
    (hG : ‖G s‖ ≤ D * Real.log (|s.im| + 2)) :
    ‖unitDifferenceRieszIntegrand G x s‖ ≤ 225 * D * x ^ s.re * logarithmicCutoffWeight (x + 2) s.im := by
  let U := |s.im| + 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hs : s ≠ 0 := by intro h; have := hσ.1; simp [h] at this; norm_num at this
  have hs' : s + 1 ≠ 0 := by intro h; have hh := congrArg Complex.re h; simp at hh; linarith [hσ.1]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hxpow := Real.rpow_pos_of_pos hx₀ s.re
  have h₀ : U ≤ 5 * ‖s‖ := ordinate_le_norm hσ.1
  have h₁ : U ≤ 5 * ‖s + 1‖ := by
    have h := ordinate_le_norm (s := s + 1) (by simp; linarith [hσ.1])
    simpa [U] using h
  have hker := norm_cpow_increment_div_riesz_le_min hx₀ zero_le_one hx hσ.2 hs hs'
  let V := ‖((((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s * (s + 1)))‖
  have hd₀ : V ≤ 225 * x ^ s.re * (1 / U) := by
    apply (hker.trans (min_le_left ..)).trans
    rw [mul_one, mul_one_div, div_le_div_iff₀ (norm_pos_iff.mpr hs) hU]
    calc
      _ ≤ (4 * x ^ s.re) * (5 * ‖s‖) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hxpow.le (norm_nonneg s)]
  have hd₁ : V ≤ 225 * x ^ s.re * ((x + 2) / U ^ 2) := by
    apply (hker.trans (min_le_right ..)).trans
    rw [Real.rpow_add hx₀, Real.rpow_one, ← mul_div_assoc, div_le_div_iff₀
      (mul_pos (norm_pos_iff.mpr hs) (norm_pos_iff.mpr hs')) (sq_pos_of_pos hU)]
    have hb : U ^ 2 ≤ (5 * ‖s‖) * (5 * ‖s + 1‖) := by
      rw [sq]; exact mul_le_mul h₀ h₁ hU.le (by positivity)
    calc
      _ ≤ (9 * (x ^ s.re * x)) * ((5 * ‖s‖) * (5 * ‖s + 1‖)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hxpow.le (mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)))]
  have hk : V ≤ 225 * x ^ s.re * min (1 / U) ((x + 2) / U ^ 2) := by
    rcases le_total (1 / U) ((x + 2) / U ^ 2) with h | h
    · simpa only [min_eq_left h] using hd₀
    · simpa only [min_eq_right h] using hd₁
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by dsimp [U]; linarith [abs_nonneg s.im])
  rw [unitDifferenceRieszIntegrand, mul_div_assoc, norm_mul]
  exact (mul_le_mul hG hk (norm_nonneg _) (mul_nonneg hD hlog)).trans_eq (by
    unfold logarithmicCutoffWeight; dsimp [U]; ring)

/-- On a vertical line the integral costs at most a quadratic logarithm
in x, including absolute convergence from measurability of the trace. -/
theorem norm_integral_unitDifferenceRieszIntegrand_le {G : ℂ → ℂ} {x c D : ℝ}
    (hx : 1 ≤ x) (hc : c ∈ Icc (1 / 2 : ℝ) 2) (hD : 0 ≤ D)
    (hm : AEStronglyMeasurable (fun t : ℝ => unitDifferenceRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)))
    (hG : ∀ t : ℝ, ‖G ((c : ℂ) + (t : ℂ) * I)‖ ≤ D * Real.log (|t| + 2)) :
    Integrable (fun t : ℝ => unitDifferenceRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)) ∧
      ‖∫ t : ℝ, unitDifferenceRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)‖ ≤
        450 * D * x ^ c * (1 + Real.log (x + 2)) ^ 2 := by
  let K := 225 * D * x ^ c
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hW := integral_logarithmicCutoffWeight (X := x + 2) (by linarith)
  have hdom (t : ℝ) : ‖unitDifferenceRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)‖ ≤ K * logarithmicCutoffWeight (x + 2) t := by
    simpa [K] using norm_unitDifferenceRieszIntegrand_le_logarithmicCutoffWeight (x := x) (s := (c : ℂ) + (t : ℂ) * I)
      hx (by simpa using hc) hD (by simpa using hG t)
  have hi := hW.1.const_mul K
  have hF := hi.mono' hm (Eventually.of_forall hdom)
  refine ⟨hF, (norm_integral_le_integral_norm _).trans ((integral_mono hF.norm hi hdom).trans ?_)⟩
  rw [integral_const_mul, hW.2]
  have hle : (Real.log (x + 2)) ^ 2 - (Real.log 2) ^ 2 + 2 * (Real.log (x + 2) + 1) ≤
      2 * (1 + Real.log (x + 2)) ^ 2 := by nlinarith [sq_nonneg (Real.log 2), sq_nonneg (1 + Real.log (x + 2)), Real.log_nonneg (by linarith : 1 ≤ x + 2)]
  exact (mul_le_mul_of_nonneg_left hle hK).trans_eq (by dsimp [K]; ring)

end AnalyticNumberTheory.DirichletSeries
