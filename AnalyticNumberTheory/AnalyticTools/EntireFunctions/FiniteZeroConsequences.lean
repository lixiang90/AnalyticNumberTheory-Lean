import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteZeroOrder

/-! # Consequences of the degree equality for finite zero sets -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {f : ℂ → ℂ}

/-- A finite-order entire function with a finite zero set is a polynomial times
the exponential of a polynomial of degree exactly its order. -/
theorem exists_polynomial_mul_exp_of_finite_zeros (hf : HasFiniteOrder f)
    (hz : {z | f z = 0}.Finite) :
    ∃ P Q : Polynomial ℂ, exactOrder f = Q.natDegree ∧
      f = fun z => P.eval z * exp (Q.eval z) := by
  obtain ⟨zs,Q,_,_,he,h⟩ := factorization_exactOrder_of_finite_zeros hf hz
  exact ⟨zeroPolynomial (analyticOrderNatAt f 0) zs,Q,he,funext h⟩

/-- An order-zero entire function with only finitely many zeros is a polynomial. -/
theorem polynomial_of_order_zero_finite_zeros (hf : EntireOrderLe f 0)
    (hz : {z | f z = 0}.Finite) : ∃ P : Polynomial ℂ, ∀ z, f z = P.eval z := by
  obtain ⟨P,Q,he,h⟩ := exists_polynomial_mul_exp_of_finite_zeros (hf.hasFiniteOrder le_rfl) hz
  have ho := exactOrder_le le_rfl hf
  rw [he] at ho
  have hQ : Q.natDegree = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast ho)
  obtain ⟨d,rfl⟩ := Polynomial.natDegree_eq_zero.mp hQ
  refine ⟨P * Polynomial.C (exp d),fun z => ?_⟩
  simp only [h, Polynomial.eval_mul, Polynomial.eval_C]

/-- A nonintegral finite order forces infinitely many distinct zeros. -/
theorem infinite_zeros_of_nonintegral_order (hf : HasFiniteOrder f)
    (h : ∀ n : ℕ, exactOrder f ≠ (n:ℝ)) : {z | f z = 0}.Infinite := by
  intro hz
  obtain ⟨_,Q,he,_⟩ := exists_polynomial_mul_exp_of_finite_zeros hf hz
  exact h Q.natDegree he

/-- At positive order, a finite zero set forces finite type at the exact exponent. -/
theorem finiteType_of_finite_zeros (hf : HasFiniteOrder f) (hp : 0 < exactOrder f)
    (hz : {z | f z = 0}.Finite) : EntireFiniteType f (exactOrder f) := by
  obtain ⟨P,Q,he,h⟩ := exists_polynomial_mul_exp_of_finite_zeros hf hz
  rw [he] at hp ⊢
  rw [h]
  exact entireFiniteType_polynomial_mul_exp P Q (Nat.cast_pos.mp hp)

/-- If no constant works in the growth estimate at the exact positive order, then
the zero set is infinite. This applies also at integral orders. -/
theorem infinite_zeros_of_not_finiteType (hf : HasFiniteOrder f) (hp : 0 < exactOrder f)
    (h : ¬ EntireFiniteType f (exactOrder f)) : {z | f z = 0}.Infinite :=
  fun hz => h (finiteType_of_finite_zeros hf hp hz)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
