import AnalyticNumberTheory.ExponentialSums.QuadraticCyclotomicDescent
import AnalyticNumberTheory.DirichletLFunctions.QuadraticCyclotomicProducts

/-! # An integral norm identity for the quadratic sine ratio

Specializing the quadratic cyclotomic factorization at one gives integers
y and z with y² − p z² = 4p. The quotient of the conjugate factors is the
positive sine ratio and z is nonzero.
-/

noncomputable section

open Polynomial
open AnalyticNumberTheory.ExponentialSums
open scoped Polynomial

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

private theorem eval_intPoly_one (T : ℤ[X]) :
    (T.map (Int.castRingHom ℂ)).eval 1 = ((T.eval 1 : ℤ) : ℂ) := by
  simpa only [map_one, Int.coe_castRingHom] using (Polynomial.eval_map_apply (p := T) (Int.castRingHom ℂ) (1 : ℤ))

private theorem eval_classFactors_twice {Y Z : ℤ[X]}
    (hR : 2*quadraticClassPolynomial p 1 =
      Y.map (Int.castRingHom ℂ) - C (Real.sqrt p : ℂ) * Z.map (Int.castRingHom ℂ))
    (hN : 2*quadraticClassPolynomial p (-1) =
      Y.map (Int.castRingHom ℂ) + C (Real.sqrt p : ℂ) * Z.map (Int.castRingHom ℂ)) :
    2*(quadraticClassPolynomial p 1).eval 1 = ((Y.eval 1 : ℤ) : ℂ) - (Real.sqrt p : ℂ)*((Z.eval 1 : ℤ) : ℂ) ∧
    2*(quadraticClassPolynomial p (-1)).eval 1 = ((Y.eval 1 : ℤ) : ℂ) + (Real.sqrt p : ℂ)*((Z.eval 1 : ℤ) : ℂ) := by
  constructor
  · simpa only [eval_mul, eval_sub, eval_C, eval_ofNat, eval_intPoly_one] using congrArg (eval (1 : ℂ)) hR
  · simpa only [eval_mul, eval_add, eval_C, eval_ofNat, eval_intPoly_one] using congrArg (eval (1 : ℂ)) hN

/-- The integral polynomial multiplying √p has nonzero value at one. -/
theorem exists_int_quadraticClassPolynomials_nonzero (hp : p % 4 = 1) :
    ∃ Y Z : ℤ[X],
      2*quadraticClassPolynomial p 1 = Y.map (Int.castRingHom ℂ) - C (Real.sqrt p : ℂ)*Z.map (Int.castRingHom ℂ) ∧
      2*quadraticClassPolynomial p (-1) = Y.map (Int.castRingHom ℂ) + C (Real.sqrt p : ℂ)*Z.map (Int.castRingHom ℂ) ∧
      Z.eval 1 ≠ 0 := by
  obtain ⟨Y,Z,hR,hN⟩ := exists_int_quadraticClassPolynomials hp
  refine ⟨Y,Z,hR,hN,fun hz => ?_⟩
  obtain ⟨hr,hn⟩ := eval_classFactors_twice hR hN
  simp only [hz, Int.cast_zero, mul_zero, sub_zero, add_zero] at hr hn
  have he := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (hr.trans hn.symm)
  exact (norm_eval_one_residue_lt_nonresidue hp).ne (congrArg norm he)

/-- The sine ratio is a quotient of conjugate quadratic numbers satisfying an integral norm equation. -/
theorem exists_int_legendreSineRatio_norm (hp : p % 4 = 1) :
    ∃ y z : ℤ, z ≠ 0 ∧ y^2 - (p : ℤ)*z^2 = 4*(p : ℤ) ∧
      legendreSineRatio p = ((y : ℝ) + Real.sqrt p * (z : ℝ)) / ((y : ℝ) - Real.sqrt p * (z : ℝ)) := by
  obtain ⟨Y,Z,hR,hN,hz⟩ := exists_int_quadraticClassPolynomials_nonzero hp
  obtain ⟨hr,hn⟩ := eval_classFactors_twice hR hN
  let y := Y.eval 1
  let z := Z.eval 1
  let r := (y : ℝ) - Real.sqrt p * (z : ℝ)
  let n := (y : ℝ) + Real.sqrt p * (z : ℝ)
  have hr' : (r : ℂ) = 2*(quadraticClassPolynomial p 1).eval 1 := by
    dsimp only [r, y, z]
    push_cast
    exact hr.symm
  have hn' : (n : ℂ) = 2*(quadraticClassPolynomial p (-1)).eval 1 := by
    dsimp only [n, y, z]
    push_cast
    exact hn.symm
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hprod : r*n = 4*(p : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, hr', hn', Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    linear_combination 4 * eval_one_quadraticClassPolynomial_mul p
  have hnorm : (y : ℝ)^2 - (p : ℝ)*(z : ℝ)^2 = 4*(p : ℝ) := by
    calc
      _ = (y : ℝ)^2 - (Real.sqrt p)^2*(z : ℝ)^2 := by rw [Real.sq_sqrt hp₀.le]
      _ = r*n := by dsimp only [r, n]; ring
      _ = _ := hprod
  refine ⟨y,z,hz,by exact_mod_cast hnorm,?_⟩
  change legendreSineRatio p = n/r
  have hpos : 0 < n/r := div_pos_iff.mpr (mul_pos_iff.mp (show 0 < n*r by rw [mul_comm, hprod]; positivity))
  have hra : |r| = 2*‖(quadraticClassPolynomial p 1).eval 1‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hr'
  have hna : |n| = 2*‖(quadraticClassPolynomial p (-1)).eval 1‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using congrArg norm hn'
  rw [← abs_of_pos hpos, abs_div, hna, hra, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact legendreSineRatio_eq_norm_classPolynomials (by omega)

end AnalyticNumberTheory.DirichletLFunctions
