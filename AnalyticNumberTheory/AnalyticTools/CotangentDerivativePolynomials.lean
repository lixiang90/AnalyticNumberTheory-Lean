import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! # Derivative polynomials for the cotangent

The recurrence factors out the minus sign from differentiating cotangent.
Consequently all polynomial coefficients are natural numbers.
-/

open Polynomial
open scoped Polynomial

namespace AnalyticNumberTheory.AnalyticTools

/-- Cotangent derivative polynomials, with the alternating sign removed. -/
noncomputable def cotDerivativePolynomial : ℕ → ℕ[X]
  | 0 => X
  | n + 1 => (1 + X ^ 2) * (cotDerivativePolynomial n).derivative

/-- At each step the constant coefficient is the previous linear coefficient. -/
theorem cotDerivativePolynomial_coeff_zero (n : ℕ) :
    (cotDerivativePolynomial (n + 1)).coeff 0 = (cotDerivativePolynomial n).coeff 1 := by
  simp [cotDerivativePolynomial, add_mul, coeff_X_pow_mul', coeff_derivative]

/-- The recurrence for every positive exponent, including the linear term.
The two contributions come from the constant and quadratic factors of the multiplier. -/
theorem cotDerivativePolynomial_coeff_succ (n k : ℕ) :
    (cotDerivativePolynomial (n + 1)).coeff (k + 1) =
      (k + 2) * (cotDerivativePolynomial n).coeff (k + 2) +
        k * (cotDerivativePolynomial n).coeff k := by
  cases k with
  | zero => simp [cotDerivativePolynomial, add_mul, coeff_X_pow_mul', coeff_derivative, Nat.mul_comm]
  | succ k =>
    rw [cotDerivativePolynomial, add_mul, one_mul, coeff_add, coeff_X_pow_mul, coeff_derivative,
      coeff_derivative]
    simp [Nat.mul_comm]

/-- No exponent above n+1 occurs in the nth derivative polynomial. -/
theorem cotDerivativePolynomial_coeff_eq_zero {n k : ℕ} (hk : n + 1 < k) :
    (cotDerivativePolynomial n).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    have h : 1 ≠ k := by omega
    simp [cotDerivativePolynomial, coeff_X, h, Ne.symm h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cotDerivativePolynomial_coeff_succ, ih (k := k + 2) (by omega),
        ih (k := k) (by omega)]
      simp

/-- The coefficient of the highest possible exponent is n!. -/
theorem cotDerivativePolynomial_top_coeff (n : ℕ) :
    (cotDerivativePolynomial n).coeff (n + 1) = n.factorial := by
  induction n with
  | zero => simp [cotDerivativePolynomial]
  | succ n ih =>
    rw [cotDerivativePolynomial_coeff_succ, cotDerivativePolynomial_coeff_eq_zero (by omega),
      ih, Nat.factorial_succ]
    simp

/-- The nth cotangent derivative polynomial has degree exactly n+1. -/
theorem cotDerivativePolynomial_natDegree (n : ℕ) :
    (cotDerivativePolynomial n).natDegree = n + 1 :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ hk => cotDerivativePolynomial_coeff_eq_zero hk)
    (by rw [cotDerivativePolynomial_top_coeff]; exact Nat.factorial_ne_zero _)

/-- The first four polynomials, in expanded form. -/
theorem cotDerivativePolynomial_first_four :
    cotDerivativePolynomial 1 = 1 + X ^ 2 ∧
    cotDerivativePolynomial 2 = 2 * X + 2 * X ^ 3 ∧
    cotDerivativePolynomial 3 = 2 + 8 * X ^ 2 + 6 * X ^ 4 ∧
    cotDerivativePolynomial 4 = 16 * X + 40 * X ^ 3 + 24 * X ^ 5 := by
  have h₁ : cotDerivativePolynomial 1 = 1 + X ^ 2 := by simp [cotDerivativePolynomial]
  have h₂ : cotDerivativePolynomial 2 = 2 * X + 2 * X ^ 3 := by
    rw [cotDerivativePolynomial, h₁]
    norm_num [derivative_X_pow]
    ring
  have h₃ : cotDerivativePolynomial 3 = 2 + 8 * X ^ 2 + 6 * X ^ 4 := by
    rw [cotDerivativePolynomial, h₂]
    norm_num [derivative_mul, derivative_X_pow]
    ring
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [cotDerivativePolynomial, h₃]
  norm_num [derivative_mul, derivative_X_pow]
  ring

end AnalyticNumberTheory.AnalyticTools
