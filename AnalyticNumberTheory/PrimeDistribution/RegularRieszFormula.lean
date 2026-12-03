import AnalyticNumberTheory.DirichletSeries.LinearRieszContour
import AnalyticNumberTheory.DirichletSeries.Operations
import AnalyticNumberTheory.PrimeDistribution.Chebyshev
import AnalyticNumberTheory.RiemannZeta.RegularLogDerivative

/-! # A regularized Riesz contour for the Chebyshev error -/

noncomputable section

open Complex MeasureTheory Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- The first unit difference of the integrated Chebyshev sum interpolates
between the inclusive values at the two adjoining integers. -/
theorem linearWeightedSum_vonMangoldt_add_one {x : ℝ} (hx : 0 ≤ x) :
    linearWeightedSum (fun n => (Λ n : ℂ)) (x + 1) - linearWeightedSum (fun n => (Λ n : ℂ)) x =
      (Chebyshev.psi x : ℂ) + (Λ (⌊x⌋₊ + 1) : ℂ) * ((x : ℂ) - ⌊x⌋₊) := by
  rw [linearWeightedSum_add_one_sub _ hx, psi_eq_sum_Icc, Complex.ofReal_sum]

/-- For c>1 the polar part of −ζ′/ζ gives x(1−1/x)²/2. The remaining
absolutely convergent integral uses the logarithmic derivative of the
entire factor (s−1)ζ(s), whose value at one is finite. -/
theorem linearRieszMean_vonMangoldt_regular_contour {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    Integrable (fun t : ℝ => linearRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)) ∧
      linearRieszMean (fun n => (Λ n : ℂ)) x =
        (x : ℂ) * (1 - (x : ℂ)⁻¹) ^ 2 / 2 - linearRieszIntegral (logDeriv riemannZeta₁) x c := by
  let a (n : ℕ) := (Λ n : ℂ)
  have hx₀ := zero_lt_one.trans_le hx
  have hl := linearRieszIntegral_lSeries a hx₀ (zero_lt_one.trans hc) (LSeriesSummable_vonMangoldt_iff.mpr hc)
  have hp := linearRieszIntegral_one_pole hx₀ hc
  have he {s : ℂ} (hs : 1 < s.re) : linearRieszIntegrand (logDeriv riemannZeta₁) x s =
      linearRieszIntegrand (fun z => (z - 1)⁻¹) x s - linearRieszIntegrand (LSeries a) x s := by
    have hs₁ : s ≠ 1 := by intro h; simp [h] at hs
    have hz := _root_.riemannZeta_ne_zero_of_one_lt_re hs
    have h₁ : riemannZeta₁ s ≠ 0 := by
      intro h
      exact hz (by rw [riemannZeta_eq_inv_sub_mul hs₁, h, mul_zero])
    have ha : LSeries a s = -logDeriv riemannZeta s := by
      rw [logDeriv_apply, ← neg_div]
      exact LSeries_vonMangoldt_eq hs
    rw [linearRieszIntegrand, linearRieszIntegrand, linearRieszIntegrand, logDeriv_riemannZeta₁_eq hs₁ h₁, ha]
    ring
  have hline (t : ℝ) := he (s := (c : ℂ) + (t : ℂ) * I) (by simpa using hc)
  have hi := hp.1.sub hl.1
  refine ⟨hi.congr (Filter.Eventually.of_forall fun t => (hline t).symm), ?_⟩
  have hR : linearRieszIntegral (logDeriv riemannZeta₁) x c =
      linearRieszIntegral (fun z => (z - 1)⁻¹) x c - linearRieszIntegral (LSeries a) x c := by
    unfold linearRieszIntegral
    simp_rw [hline]
    rw [integral_sub hp.1 hl.1, mul_sub]
  rw [hR, hp.2, if_pos hx, hl.2]
  dsimp only [a]
  ring

/-- The Chebyshev error at a real cutoff equals an explicit endpoint term
and one absolutely convergent integral. The difference kernel incorporates
the two neighboring cutoffs before integration. -/
theorem psi_sub_id_regular_difference_contour {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    Integrable (fun t : ℝ => unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)) ∧
      (Chebyshev.psi x : ℂ) - (x : ℂ) = -1 / 2 - (Λ (⌊x⌋₊ + 1) : ℂ) * ((x : ℂ) - ⌊x⌋₊) -
        (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) x ((c : ℂ) + (t : ℂ) * I)) := by
  let a (n : ℕ) := (Λ n : ℂ)
  let R (y : ℝ) := linearRieszIntegral (logDeriv riemannZeta₁) y c
  have hW {y : ℝ} (hy : 1 ≤ y) : linearWeightedSum a y = ((y : ℂ) - 1) ^ 2 / 2 - (y : ℂ) * R y := by
    have he := (linearRieszMean_vonMangoldt_regular_contour hy hc).2
    change linearWeightedSum a y / (y : ℂ) = (y : ℂ) * (1 - (y : ℂ)⁻¹) ^ 2 / 2 - R y at he
    have hy₀ := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hy).ne'
    field_simp [hy₀] at he ⊢
    linear_combination he
  have hx' : 1 ≤ x + 1 := by linarith
  have hi := integral_unitDifferenceRieszIntegrand (logDeriv riemannZeta₁) (zero_lt_one.trans_le hx)
    (linearRieszMean_vonMangoldt_regular_contour hx hc).1 (linearRieszMean_vonMangoldt_regular_contour hx' hc).1
  refine ⟨hi.1, ?_⟩
  have hd := linearWeightedSum_vonMangoldt_add_one (zero_le_one.trans hx)
  change linearWeightedSum a (x + 1) - linearWeightedSum a x = _ at hd
  rw [hW hx', hW hx] at hd
  rw [hi.2]
  change _ = _ - (((x + 1 : ℝ) : ℂ) * R (x + 1) - (x : ℂ) * R x)
  push_cast at hd ⊢
  linear_combination -hd

end AnalyticNumberTheory.PrimeDistribution
