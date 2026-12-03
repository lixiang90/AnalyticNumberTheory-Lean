import AnalyticNumberTheory.PrimeDistribution.NonprincipalSharpExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.UniformZetaExplicitFormula

/-! # A common sharp explicit formula for every Dirichlet character -/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- Even for an imprimitive principal character, the error after the exact omitted
prime-power correction equals the ordinary zeta error. -/
theorem principal_explicit_error_eq_zeta (q : ℕ) [NeZero q] (x T : ℝ) :
    characterExplicitApproximation (1 : DirichletCharacter ℂ q) x T - midpointPsiChar x (1 : DirichletCharacter ℂ q) =
      zetaExplicitApproximation x T - (midpointPsi x : ℂ) := by
  rw [midpointPsiChar_one_eq_midpointPsi_sub]
  simp only [characterExplicitApproximation,ite_true,eq_self]
  abel

/-- The same absolute constant works for every character and every x,T at least
two, with conductor one in the principal case. -/
theorem uniform_character_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], ∀ (χ : DirichletCharacter ℂ q) {x T : ℝ},
      2 ≤ x → 2 ≤ T → ‖characterExplicitApproximation χ x T - midpointPsiChar x χ‖ ≤
        C*explicitFormulaErrorScale χ.conductor x T := by
  obtain ⟨A,hA,HA⟩ := uniform_zeta_explicit_formula
  obtain ⟨B,hB,HB⟩ := uniform_nonprincipal_character_explicit_formula
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro q _ χ x T hx hT
  have hE := explicitFormulaErrorScale_nonneg χ.conductor (by linarith : 1 ≤ x) (by linarith : 0 < T)
  by_cases hn : χ = 1
  · subst χ
    rw [principal_explicit_error_eq_zeta]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A B) hE)
    simpa only [DirichletCharacter.conductor_one,explicitFormulaErrorScale,Nat.cast_one,one_mul] using HA hx hT
  · exact (HB hn hx hT).trans (mul_le_mul_of_nonneg_right (le_max_right A B) hE)

/-- At an inclusive integer cutoff only the character-weighted half jump must be
added to the approximation. The remaining error is O(N(log²N+log²(f(T+3)))/T). -/
theorem uniform_character_explicit_formula_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], ∀ (χ : DirichletCharacter ℂ q) {N : ℕ} {T : ℝ},
      2 ≤ N → 2 ≤ T → ‖characterExplicitApproximation χ N T + χ N*(Λ N : ℂ)/2 - psiChar N χ‖ ≤
        C*(((N : ℝ)/T)*((Real.log N)^2+(Real.log ((χ.conductor : ℝ)*(T+3)))^2)) := by
  obtain ⟨C,hC,HC⟩ := uniform_character_explicit_formula
  refine ⟨3*C,by positivity,?_⟩
  intro q _ χ N T hN hT
  have he : characterExplicitApproximation χ N T + χ N*(Λ N : ℂ)/2 - psiChar N χ =
      characterExplicitApproximation χ N T - midpointPsiChar N χ := by rw [midpointPsiChar_nat]; ring
  rw [he]
  exact (HC χ (by exact_mod_cast hN) hT).trans ((mul_le_mul_of_nonneg_left
    (explicitFormulaErrorScale_nat_le χ.conductor hN (by linarith : 0 < T)) hC.le).trans_eq (by ring))

end AnalyticNumberTheory.PrimeDistribution
