import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ExponentialOrder

/-! # The exact degree in the finite-zero case of Hadamard factorization -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {f : ℂ → ℂ}

/-- A finite zero set supplies a complete list of the nonzero zeros, repeated
according to analytic multiplicity. The list need not be part of the input. -/
theorem exists_nonzero_zero_list (hf : HasFiniteOrder f) (hz : {z | f z = 0}.Finite) :
    ∃ zs : List ℂ, (∀ a ∈ zs, a ≠ 0) ∧
      (∀ z ≠ 0, zs.count z = analyticOrderNatAt f z) := by
  have hne : f ≠ 0 := by
    intro he
    exact Set.infinite_univ (α := ℂ) (hz.subset (fun z _ => by simp [he]))
  have ho := entireOrderLe_exactOrder hf
  rcases hadamard_factorization ho.1 hne (exactOrder_nonneg _) ho with
    ⟨zs,_,_,h₁,h₂,_⟩ | ⟨a,Q,_,ha,ha',_,hs,he⟩
  · exact ⟨zs,h₁,h₂⟩
  · obtain ⟨R,hR⟩ := (hz.image (fun z => ‖z‖)).bddAbove
    exfalso
    apply Set.infinite_univ (α := ℕ)
    apply (ha' R).subset
    intro n _
    have he' : f (a n) = 0 := by
      rw [he, (canonicalProduct_eq_zero_iff ha hs _).mpr ⟨n,rfl⟩, mul_zero]
    exact hR ⟨a n,he',rfl⟩

/-- The polynomial part from the origin and the normalized nonzero linear factors. -/
def zeroPolynomial (m : ℕ) (zs : List ℂ) : Polynomial ℂ :=
  Polynomial.X ^ m * (zs.map (fun a => 1 - Polynomial.X * Polynomial.C a⁻¹)).prod

/-- Evaluation recovers the finite product with multiplicities. -/
theorem eval_zeroPolynomial (m : ℕ) (zs : List ℂ) (z : ℂ) :
    (zeroPolynomial m zs).eval z = z^m * (zs.map (fun a => 1-z/a)).prod := by
  simp [zeroPolynomial, Polynomial.eval_list_prod, List.map_map, Function.comp_def, div_eq_mul_inv]
  left
  simp only [mul_comm _ z]

/-- An entire function of finite order with finitely many zeros is a polynomial times
the exponential of a polynomial. Its exact order equals the degree in the exponent. -/
theorem factorization_exactOrder_of_finite_zeros (hf : HasFiniteOrder f)
    (hz : {z | f z = 0}.Finite) :
    ∃ (zs : List ℂ) (Q : Polynomial ℂ), (∀ a ∈ zs, a ≠ 0) ∧
      (∀ z ≠ 0, zs.count z = analyticOrderNatAt f z) ∧
      exactOrder f = Q.natDegree ∧
      ∀ z, f z = (zeroPolynomial (analyticOrderNatAt f 0) zs).eval z * exp (Q.eval z) := by
  obtain ⟨zs,hzs,hcount⟩ := exists_nonzero_zero_list hf hz
  have hne : f ≠ 0 := by
    intro he
    exact Set.infinite_univ (α := ℂ) (hz.subset (fun z _ => by simp [he]))
  have ho := entireOrderLe_exactOrder hf
  obtain ⟨Q,hQ,h⟩ := (hadamard_factorization_of_finite_zeros ho.1 hne (exactOrder_nonneg _) ho
    (Nat.lt_floor_add_one (exactOrder f)) hzs hcount).1
  let P := zeroPolynomial (analyticOrderNatAt f 0) zs
  have he (z : ℂ) : f z = P.eval z * exp (Q.eval z) := by
    unfold P
    rw [h, eval_zeroPolynomial]
    ring
  refine ⟨zs,Q,hzs,hcount,le_antisymm ?_ ?_,he⟩
  · have hu : EntireOrderLe f Q.natDegree := by
      exact (show f = (fun z => P.eval z * exp (Q.eval z)) from funext he).symm ▸
        entireOrderLe_polynomial_mul_exp P Q
    exact exactOrder_le (Nat.cast_nonneg _) hu
  · exact (Nat.cast_le.mpr hQ).trans (Nat.floor_le (exactOrder_nonneg _))

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
