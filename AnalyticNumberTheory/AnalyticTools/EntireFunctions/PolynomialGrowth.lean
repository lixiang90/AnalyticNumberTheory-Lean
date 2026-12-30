import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteType
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Polynomials and exponential polynomials as entire functions of finite type -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- Outside the unit disk the sum of the coefficient norms controls polynomial growth. -/
theorem polynomial_norm_le_pow (P : Polynomial ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖P.eval z‖ ≤ (∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖) * ‖z‖^P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)

/-- A polynomial is of finite type at every strictly positive exponent. -/
theorem entireFiniteType_polynomial (P : Polynomial ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    EntireFiniteType (fun z => P.eval z) ρ := by
  let A := ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨P.differentiable,A + P.natDegree/ρ,by positivity,fun z hz => ?_⟩
  have hz' := zero_lt_one.trans_le hz
  have ha : A ≤ Real.exp (A * ‖z‖^ρ) :=
    (le_mul_of_one_le_right hA (Real.one_le_rpow hz hρ.le)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hp : ‖z‖^P.natDegree ≤ Real.exp (P.natDegree/ρ * ‖z‖^ρ) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hz',Real.exp_le_exp]
    calc
      _ ≤ ‖z‖^ρ / ρ * (P.natDegree : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.log_le_rpow_div (norm_nonneg z) hρ) (by positivity)
      _ = _ := by ring
  rw [add_mul, Real.exp_add]
  exact (polynomial_norm_le_pow P hz).trans
    (mul_le_mul ha hp (by positivity) (Real.exp_pos _).le)

/-- Every polynomial, including a nonconstant polynomial, has order at most zero. -/
theorem entireOrderLe_polynomial (P : Polynomial ℂ) : EntireOrderLe (fun z => P.eval z) 0 :=
  (entireOrderLe_iff_finiteType_add le_rfl).mpr
    (fun ε hε => by rw [zero_add]; exact entireFiniteType_polynomial P hε)

/-- The exact order of a polynomial is zero. -/
theorem exactOrder_polynomial (P : Polynomial ℂ) : exactOrder (fun z => P.eval z) = 0 :=
  le_antisymm (exactOrder_le le_rfl (entireOrderLe_polynomial P)) (exactOrder_nonneg _)

/-- The exponential of a polynomial has finite type at its degree, including degree zero. -/
theorem entireFiniteType_exp_polynomial (Q : Polynomial ℂ) :
    EntireFiniteType (fun z => exp (Q.eval z)) Q.natDegree := by
  refine ⟨Q.differentiable.cexp,∑ i ∈ Finset.range (Q.natDegree+1), ‖Q.coeff i‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _),fun z hz => ?_⟩
  rw [norm_exp,Real.exp_le_exp,Real.rpow_natCast]
  exact (re_le_norm _).trans (polynomial_norm_le_pow Q hz)

/-- A polynomial prefactor does not increase the order bound given by the degree
of the polynomial in the exponent. -/
theorem entireOrderLe_polynomial_mul_exp (P Q : Polynomial ℂ) :
    EntireOrderLe (fun z => P.eval z * exp (Q.eval z)) Q.natDegree := by
  simpa only [Pi.mul_def, max_eq_right (Nat.cast_nonneg Q.natDegree)] using
    (entireOrderLe_polynomial P).mul (entireFiniteType_exp_polynomial Q).entireOrderLe

/-- For positive degree the product with a polynomial still has finite type at that degree. -/
theorem entireFiniteType_polynomial_mul_exp (P Q : Polynomial ℂ) (h : 0 < Q.natDegree) :
    EntireFiniteType (fun z => P.eval z * exp (Q.eval z)) Q.natDegree :=
  (entireFiniteType_polynomial P (Nat.cast_pos.mpr h)).mul (entireFiniteType_exp_polynomial Q)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
