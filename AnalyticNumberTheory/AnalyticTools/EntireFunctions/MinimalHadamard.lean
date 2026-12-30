import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ExponentialOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.GenusShift
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ZeroEnumeration

/-! # Hadamard factorization at the least admissible genus -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {f : ℂ → ℂ} {a : ℕ → ℂ}

/-- Hadamard factorization with the least admissible genus of the nonzero zeros,
which may be strictly smaller than the floor of the order of the function. -/
theorem EnumeratesNonzeroZeros.minimal_factorization (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ Nat.floor (exactOrder f) ∧ ∀ z : ℂ,
      f z = z ^ analyticOrderNatAt f 0 * exp (Q.eval z) *
        canonicalProduct a (canonicalGenus a) z := by
  have hfin := ha.finiteExponent hf hne
  have hp := Nat.le_floor ((convergenceExponent_mem_genus_Icc ha.ne_zero hfin).1.trans
    (ha.exponent_le_order hf hne))
  have ho := entireOrderLe_exactOrder hf
  obtain ⟨_,Q,hQ,he⟩ := hadamard_factorization_of_zeros ho.1 hne (exactOrder_nonneg _) ho
    (Nat.lt_floor_add_one _) ha.ne_zero ha.finite ha.count
  refine ⟨Q + genusShiftPolynomial a (canonicalGenus a) (Nat.floor (exactOrder f)),
    (Polynomial.natDegree_add_le _ _).trans (max_le hQ (natDegree_genusShiftPolynomial a hp)),
    fun z => ?_⟩
  rw [he z, canonicalProduct_change_genus ha.ne_zero (summable_canonicalGenus ha.ne_zero hfin)
    hp z, Polynomial.eval_add, exp_add]
  ring

/-- At least one of the two nontrivial factors accounts for the full growth order.
This criterion needs the upper degree bound on the exponential factor. -/
theorem EnumeratesNonzeroZeros.order_eq_max (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) {Q : Polynomial ℂ}
    (hQ : Q.natDegree ≤ Nat.floor (exactOrder f))
    (he : ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * exp (Q.eval z) *
      canonicalProduct a (canonicalGenus a) z) :
    exactOrder f = max (Q.natDegree:ℝ) (convergenceExponent a) := by
  have hfin := ha.finiteExponent hf hne
  have hp := entireOrderLe_canonicalProduct_convergenceExponent ha.ne_zero
    (summable_canonicalGenus ha.ne_zero hfin) (convergenceExponent_mem_genus_Icc ha.ne_zero hfin).1
  refine le_antisymm ?_ (max_le ((Nat.cast_le.mpr hQ).trans
    (Nat.floor_le (exactOrder_nonneg _))) (ha.exponent_le_order hf hne))
  apply exactOrder_le (le_max_of_le_left (Nat.cast_nonneg _))
  have h := ((entireOrderLe_pow (analyticOrderNatAt f 0)).mul
    (entireFiniteType_exp_polynomial Q).entireOrderLe).mul hp
  simp only [Pi.mul_def, max_eq_right (Nat.cast_nonneg Q.natDegree)] at h
  exact (funext he).symm ▸ h

/-- For nonintegral order the exponent of convergence is the full order,
since the degree term in the maximum is an integer. -/
theorem EnumeratesNonzeroZeros.exponent_eq_order_of_nonintegral
    (ha : EnumeratesNonzeroZeros f a) (hf : HasFiniteOrder f) (hne : f ≠ 0)
    (h : ∀ n : ℕ, exactOrder f ≠ (n:ℝ)) :
    convergenceExponent a = exactOrder f := by
  obtain ⟨Q,hQ,he⟩ := ha.minimal_factorization hf hne
  have hm := ha.order_eq_max hf hne hQ he
  rcases le_total (Q.natDegree:ℝ) (convergenceExponent a) with h₁|h₂
  · exact (hm.trans (max_eq_right h₁)).symm
  · exact (h Q.natDegree (hm.trans (max_eq_left h₂))).elim

/-- When the exponent of convergence is strictly smaller than the order, the degree
of the exponential factor realizes the order exactly. -/
theorem EnumeratesNonzeroZeros.degree_eq_order_of_lt (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) (h : convergenceExponent a < exactOrder f)
    {Q : Polynomial ℂ} (hQ : Q.natDegree ≤ Nat.floor (exactOrder f))
    (he : ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * exp (Q.eval z) *
      canonicalProduct a (canonicalGenus a) z) : (Q.natDegree:ℝ) = exactOrder f := by
  have hm := ha.order_eq_max hf hne hQ he
  rcases le_total (Q.natDegree:ℝ) (convergenceExponent a) with h₁|h₂
  · exact (h.ne (hm.trans (max_eq_right h₁)).symm).elim
  · exact (hm.trans (max_eq_left h₂)).symm

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
