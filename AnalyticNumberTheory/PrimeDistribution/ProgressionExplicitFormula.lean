import AnalyticNumberTheory.PrimeDistribution.InducedCharacterExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.MidpointProgressions

/-! # The exact height-ordered explicit formula in each reduced residue class -/

noncomputable section

open Complex Filter Finset
open scoped Topology Classical ArithmeticFunction.vonMangoldt

namespace AnalyticNumberTheory.PrimeDistribution

/-- The character average of the explicit zero sums at one common symmetric height. -/
def progressionExplicitApproximation (q a : ℕ) [NeZero q] (x T : ℝ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a)*characterExplicitApproximation χ x T

/-- For a reduced residue class, the common-height zero formula converges at all real
cutoffs x>1, including the half weight of a prime power in that class. -/
theorem tendsto_explicit_formula_midpointPsiAP {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {x : ℝ} (hx : 1 < x) :
    Tendsto (progressionExplicitApproximation q a x) atTop (𝓝 (midpointPsiAP x q a : ℂ)) := by
  rw [midpointPsiAP_eq_inv_totient_mul_sum (NeZero.ne q) ha]
  apply Filter.Tendsto.const_mul
  exact tendsto_finsetSum _ fun χ _ => (tendsto_characterExplicitApproximation χ hx).const_mul (star (χ a))

/-- Away from prime powers in the selected residue class the explicit formula gives
the ordinary inclusive sum, including when a different class has a jump. -/
theorem tendsto_explicit_formula_psiAP_of_not_primePower {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {x : ℝ} (hx : 1 < x) (hs : ∀ n : ℕ, n ≡ a [MOD q] → IsPrimePow n → (n : ℝ) ≠ x) :
    Tendsto (progressionExplicitApproximation q a x) atTop (𝓝 (psiAP x q a : ℂ)) := by
  simpa only [midpointPsiAP_eq_psiAP_of_not_primePower hs] using tendsto_explicit_formula_midpointPsiAP ha hx

/-- At an integral cutoff the class containing N has precisely one half of Λ(N)
added back to recover the inclusive progression count. -/
theorem tendsto_explicit_formula_psiAP_nat {q a N : ℕ} [NeZero q] (ha : a.Coprime q) (hN : 1 < N) :
    Tendsto (fun T => progressionExplicitApproximation q a N T +
      ((if N ≡ a [MOD q] then Λ N/2 else 0 : ℝ) : ℂ)) atTop (𝓝 (psiAP N q a : ℂ)) := by
  have H := (tendsto_explicit_formula_midpointPsiAP ha (by exact_mod_cast hN : 1 < (N : ℝ))).add_const
    ((if N ≡ a [MOD q] then Λ N/2 else 0 : ℝ) : ℂ)
  simpa only [midpointPsiAP_nat,Complex.ofReal_sub,sub_add_cancel] using H

end AnalyticNumberTheory.PrimeDistribution
