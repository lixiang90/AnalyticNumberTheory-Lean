import AnalyticNumberTheory.DirichletSeries.LinearMeanDifferences
import AnalyticNumberTheory.DirichletSeries.Perron

/-! # The first Riesz contour and a simple pole at one -/

noncomputable section

open Complex MeasureTheory Finset
namespace AnalyticNumberTheory.DirichletSeries

/-- The integrand for the first normalized Riesz mean. -/
def linearRieszIntegrand (G : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  G s * (x : ℂ) ^ s / (s * (s + 1))

/-- The normalized vertical-line integral of the first Riesz kernel,
parametrized by its real ordinate. -/
def linearRieszIntegral (G : ℂ → ℂ) (x c : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, linearRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)

private theorem denom_one (s : ℂ) : rieszDenom 1 s = s * (s + 1) := by
  simp [rieszDenom, Finset.prod_range_succ]

/-- Absolute convergence on the chosen vertical line gives the normalized
finite mean at every positive real cutoff, including its integer endpoints. -/
theorem linearRieszIntegral_lSeries (a : ℕ → ℂ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (ha : LSeriesSummable a (c : ℂ)) :
    Integrable (fun t : ℝ => linearRieszIntegrand (LSeries a) x ((c : ℂ) + (t : ℂ) * I)) ∧
      linearRieszIntegral (LSeries a) x c = linearRieszMean a x := by
  have hxc := Complex.ofReal_ne_zero.mpr hx.ne'
  have he (s : ℂ) : LSeries a s * (x : ℂ) ^ (s + (1 : ℕ)) / rieszDenom 1 s =
      (x : ℂ) * linearRieszIntegrand (LSeries a) x s := by
    rw [Nat.cast_one, Complex.cpow_add _ _ hxc, Complex.cpow_one, denom_one, linearRieszIntegrand]; ring
  have hI := integrable_LSeries_riesz (k := 1) le_rfl hx hc ha
  have H := riesz_perron_formula (k := 1) le_rfl hx hc ha
  simp_rw [he] at hI H
  refine ⟨(integrable_const_mul_iff hxc.isUnit _).mp hI, ?_⟩
  rw [integral_const_mul] at H
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one, Complex.ofReal_sub, Complex.ofReal_natCast] at H
  rw [linearRieszMean, eq_div_iff hxc, linearRieszIntegral, linearWeightedSum]
  linear_combination H

/-- The pole (s−1)⁻¹ contributes x(1−1/x)²/2 for x≥1. Shifting s by
one turns its kernel into the second Riesz kernel, and gives zero for
positive x below one. -/
theorem linearRieszIntegral_one_pole {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Integrable (fun t : ℝ => linearRieszIntegrand (fun s => (s - 1)⁻¹) x ((c : ℂ) + (t : ℂ) * I)) ∧
      linearRieszIntegral (fun s => (s - 1)⁻¹) x c =
        if 1 ≤ x then (x : ℂ) * (1 - (x : ℂ)⁻¹) ^ 2 / 2 else 0 := by
  let u := c - 1
  have hu : 0 < u := by dsimp [u]; linarith
  have he (t : ℝ) : linearRieszIntegrand (fun s => (s - 1)⁻¹) x ((c : ℂ) + (t : ℂ) * I) =
      (x : ℂ) * ((x : ℂ) ^ ((u : ℂ) + (t : ℂ) * I) / rieszDenom 2 ((u : ℂ) + (t : ℂ) * I)) := by
    let w := (u : ℂ) + (t : ℂ) * I
    have hs : (c : ℂ) + (t : ℂ) * I = w + 1 := by dsimp [w, u]; push_cast; ring
    change _ = (x : ℂ) * ((x : ℂ) ^ w / rieszDenom 2 w)
    rw [hs, linearRieszIntegrand, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    simp [rieszDenom, Finset.prod_range_succ, div_eq_mul_inv, mul_inv_rev, show w + 1 + 1 = w + 2 by ring]
    <;> ring
  let k (t : ℝ) := (x : ℂ) ^ ((u : ℂ) + (t : ℂ) * I) / rieszDenom 2 ((u : ℂ) + (t : ℂ) * I)
  have hi : Integrable k := integrable_cpow_div_rieszDenom (by norm_num : 1 ≤ 2) hx hu
  refine ⟨(hi.const_mul (x : ℂ)).congr (Filter.Eventually.of_forall fun t => (he t).symm), ?_⟩
  unfold linearRieszIntegral
  simp_rw [he]
  rw [integral_const_mul, mul_left_comm, ← rieszKernel, rieszKernel_eq (by norm_num : 1 ≤ 2) hx hu]
  by_cases h : 1 ≤ x
  · simp [h, Nat.factorial_succ]; ring
  · simp [h]

/-- The contour kernel for the additive unit difference of the
unnormalized first Riesz mean. -/
def unitDifferenceRieszIntegrand (G : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  G s * ((((x + 1 : ℝ) : ℂ) ^ (s + 1)) - (x : ℂ) ^ (s + 1)) / (s * (s + 1))

/-- When the Riesz integrals converge absolutely at x and x+1, their
weighted difference is an absolutely convergent integral with the
difference of powers in its numerator. -/
theorem integral_unitDifferenceRieszIntegrand (G : ℂ → ℂ) {x c : ℝ} (hx : 0 < x)
    (h₀ : Integrable fun t : ℝ => linearRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I))
    (h₁ : Integrable fun t : ℝ => linearRieszIntegrand G (x + 1) ((c : ℂ) + (t : ℂ) * I)) :
    Integrable (fun t : ℝ => unitDifferenceRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)) ∧
      (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, unitDifferenceRieszIntegrand G x ((c : ℂ) + (t : ℂ) * I)) =
        ((x + 1 : ℝ) : ℂ) * linearRieszIntegral G (x + 1) c - (x : ℂ) * linearRieszIntegral G x c := by
  have he (s : ℂ) : unitDifferenceRieszIntegrand G x s =
      ((x + 1 : ℝ) : ℂ) * linearRieszIntegrand G (x + 1) s - (x : ℂ) * linearRieszIntegrand G x s := by
    rw [unitDifferenceRieszIntegrand, linearRieszIntegrand, linearRieszIntegrand,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith : x + 1 ≠ 0)),
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
    simp only [Complex.cpow_one]
    ring
  simp_rw [he]
  refine ⟨(h₁.const_mul _).sub (h₀.const_mul _), ?_⟩
  rw [integral_sub (h₁.const_mul _) (h₀.const_mul _), integral_const_mul, integral_const_mul]
  unfold linearRieszIntegral
  ring

end AnalyticNumberTheory.DirichletSeries
