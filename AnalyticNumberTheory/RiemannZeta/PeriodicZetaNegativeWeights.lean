import AnalyticNumberTheory.AnalyticTools.CotangentDerivatives
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFrequency

/-! # Explicit negative integral weights of periodic zeta -/

noncomputable section

open Complex Real Polynomial HurwitzZeta
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.RiemannZeta

private theorem sin_pi_mul_ne_zero {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0) :
    Real.sin (π * a) ≠ 0 := by
  rintro hz
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
  apply ha
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨k, ?_⟩
  simpa using (mul_right_cancel₀ Real.pi_ne_zero (hk.trans (mul_comm π a)))

/-- Every negative integral weight of periodic zeta is a polynomial in
cot(πa), multiplied by the explicit factor (i/2)^(n+1). -/
theorem expZeta_neg_nat_eq_cotDerivativePolynomial {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    expZeta a (-(n : ℂ)) = (I / 2) ^ (n + 1) *
      (aeval (Real.cot (π * a)) (cotDerivativePolynomial n) : ℝ) := by
  have hD := iteratedDeriv_cot_mul_linear Complex.ofRealCLM n (sin_pi_mul_ne_zero ha)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg] at hD
  have hratio : -(π : ℂ) / (2 * π * I) = I / 2 := by
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    linear_combination -I_sq
  rw [expZeta_neg_nat_eq_iteratedDeriv_cotangent ha hn, iteratedDeriv_const_mul_field, hD]
  rw [show I / 2 * ((-(π : ℂ)) ^ n * (aeval (Real.cot (π * a)) (cotDerivativePolynomial n) : ℝ))
        / (2 * π * I) ^ n =
      ((-(π : ℂ)) / (2 * π * I)) ^ n * (I / 2) *
        (aeval (Real.cot (π * a)) (cotDerivativePolynomial n) : ℝ) by
      rw [div_pow]; ring, hratio, pow_succ]

/-- Coefficient expansion through degree n+1 at every nonintegral frequency. -/
theorem expZeta_neg_nat_eq_cotangent_sum {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    expZeta a (-(n : ℂ)) = (I / 2) ^ (n + 1) *
      ∑ k ∈ Finset.range (n + 2), ((cotDerivativePolynomial n).coeff k : ℂ) *
        (Real.cot (π * a) : ℂ) ^ k := by
  rw [expZeta_neg_nat_eq_cotDerivativePolynomial ha hn, aeval_eq_sum_range, cotDerivativePolynomial_natDegree]
  simp

/-- At weights -1 through -4 the values are explicit polynomials of degrees
two through five in the real cotangent. -/
theorem expZeta_first_four_negative_weights {a : ℝ} (ha : (a : UnitAddCircle) ≠ 0) :
    let x : ℂ := Real.cot (π * a)
    expZeta a (-1) = -(1 + x ^ 2) / 4 ∧
    expZeta a (-2) = -I * (x + x ^ 3) / 4 ∧
    expZeta a (-3) = (1 + 4 * x ^ 2 + 3 * x ^ 4) / 8 ∧
    expZeta a (-4) = I * (2 * x + 5 * x ^ 3 + 3 * x ^ 5) / 4 := by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := cotDerivativePolynomial_first_four
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | rw [show (-1 : ℂ) = -(1 : ℕ) by norm_num, expZeta_neg_nat_eq_cotDerivativePolynomial ha (by decide : 0 < 1), p₁]
    | rw [show (-2 : ℂ) = -(2 : ℕ) by norm_num, expZeta_neg_nat_eq_cotDerivativePolynomial ha (by decide : 0 < 2), p₂]
    | rw [show (-3 : ℂ) = -(3 : ℕ) by norm_num, expZeta_neg_nat_eq_cotDerivativePolynomial ha (by decide : 0 < 3), p₃]
    | rw [show (-4 : ℂ) = -(4 : ℕ) by norm_num, expZeta_neg_nat_eq_cotDerivativePolynomial ha (by decide : 0 < 4), p₄]
  all_goals
    norm_num [_root_.map_ofNat, div_pow, Complex.I_sq, pow_succ]
    <;> ring_nf
    <;> norm_num [Complex.I_sq, pow_succ]

end AnalyticNumberTheory.RiemannZeta
