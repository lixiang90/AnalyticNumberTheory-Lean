import AnalyticNumberTheory.PrimeDistribution.MidpointConductorReduction

/-! # Half-weight Chebyshev functions in residue classes -/

noncomputable section

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt

namespace AnalyticNumberTheory.PrimeDistribution

/-- The Chebyshev sum in a residue class with the endpoint counted at half weight. -/
def midpointPsiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with n ≡ a [MOD q], endpointWeight (1/2) x n * Λ n

/-- There is no midpoint correction away from prime powers in the selected residue class. -/
theorem midpointPsiAP_eq_psiAP_of_not_primePower {x : ℝ} {q a : ℕ}
    (hx : ∀ n : ℕ, n ≡ a [MOD q] → IsPrimePow n → (n : ℝ) ≠ x) :
    midpointPsiAP x q a = psiAP x q a := by
  classical
  unfold midpointPsiAP psiAP
  apply sum_congr rfl
  intro n hn
  by_cases hp : IsPrimePow n
  · simp [endpointWeight,hx n (mem_filter.mp hn).2 hp]
  · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

/-- At an integer only the residue class containing the endpoint loses half its mass. -/
theorem midpointPsiAP_nat (N q a : ℕ) :
    midpointPsiAP N q a = psiAP N q a - if N ≡ a [MOD q] then Λ N/2 else 0 := by
  classical
  cases N with
  | zero => simp [midpointPsiAP,psiAP]
  | succ N =>
    have hwt (n : ℕ) : endpointWeight (1/2) ((N+1 : ℕ) : ℝ) n * Λ n =
        Λ n - (if n=N+1 then Λ (N+1)/2 else 0) := by
      by_cases he : n=N+1
      · subst n; simp [endpointWeight]; ring
      · simp only [endpointWeight,Nat.cast_inj,ite_eq_right he,one_mul,sub_zero]
    change (∑ n ∈ (Icc 1 ⌊((N+1 : ℕ) : ℝ)⌋₊).filter (fun n => n ≡ a [MOD q]),
      endpointWeight (1/2) ((N+1 : ℕ) : ℝ) n * Λ n) = _
    simp only [Nat.floor_natCast,hwt,sum_sub_distrib,psiAP]
    congr 1
    simp [Finset.sum_ite_eq']

/-- Character orthogonality recovers the midpoint sum in any reduced residue class. -/
theorem midpointPsiAP_eq_inv_totient_mul_sum {q a : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) (x : ℝ) :
    (midpointPsiAP x q a : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a) * midpointPsiChar x χ := by
  classical
  rw [midpointPsiAP,Complex.ofReal_sum]
  simp_rw [midpointPsiChar_eq_weighted_sum]
  exact sum_filter_modEq_eq_inv_totient_mul_sum_char hq ha (Icc 1 ⌊x⌋₊)
    (fun n => ((endpointWeight (1/2) x n * Λ n : ℝ) : ℂ))

end AnalyticNumberTheory.PrimeDistribution
