import AnalyticNumberTheory.PrimeDistribution.ProgressionExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.UniformCharacterExplicitFormula

/-! # Uniform finite-height explicit formulas in arithmetic progressions -/

noncomputable section

open Complex Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- A uniform bound on a family indexed by all characters is preserved by its
normalized character average, including at modulus one. -/
theorem norm_inv_totient_character_sum_le {q : ℕ} [NeZero q] (a : ℕ)
    (F : DirichletCharacter ℂ q → ℂ) {B : ℝ} (hB : ∀ χ, ‖F χ‖ ≤ B) :
    ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a)*F χ‖ ≤ B := by
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, star (χ a)*F χ‖ ≤ (q.totient : ℝ)*B := calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖star (χ a)*F χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := sum_le_sum fun χ _ => by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod q))).trans (hB χ)
    _ = _ := by simp [card_dirichletCharacter_eq_totient]
  rw [norm_mul,norm_inv,← Complex.ofReal_natCast,Complex.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)).trans_eq (by field_simp)

/-- The common-height explicit formula approximates the midpoint count in every
reduced class with one absolute constant for all moduli and all x,T at least two. -/
theorem uniform_progression_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} [NeZero q], a.Coprime q → ∀ {x T : ℝ},
      2 ≤ x → 2 ≤ T → ‖progressionExplicitApproximation q a x T - (midpointPsiAP x q a : ℂ)‖ ≤
        C*explicitFormulaErrorScale q x T := by
  obtain ⟨C,hC,HC⟩ := uniform_character_explicit_formula
  refine ⟨C,hC,?_⟩
  intro q a _ ha x T hx hT
  rw [midpointPsiAP_eq_inv_totient_mul_sum (NeZero.ne q) ha,progressionExplicitApproximation,
    ← mul_sub,← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply norm_inv_totient_character_sum_le
  intro χ
  exact (HC χ hx hT).trans (mul_le_mul_of_nonneg_left (explicitFormulaErrorScale_mono_modulus
    (Nat.pos_of_ne_zero χ.conductor_ne_zero) (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
    (by linarith : 0 ≤ x) hT) hC.le)

/-- Away from jumps in the chosen class the ordinary inclusive count has the
same bound, even when x is a prime power in a different class. -/
theorem uniform_progression_explicit_formula_of_not_primePower :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ} [NeZero q], a.Coprime q → ∀ {x T : ℝ},
      2 ≤ x → 2 ≤ T → (∀ n : ℕ, n ≡ a [MOD q] → IsPrimePow n → (n : ℝ) ≠ x) →
      ‖progressionExplicitApproximation q a x T - (psiAP x q a : ℂ)‖ ≤ C*explicitFormulaErrorScale q x T := by
  obtain ⟨C,hC,HC⟩ := uniform_progression_explicit_formula
  refine ⟨C,hC,?_⟩
  intro q a _ ha x T hx hT hj
  simpa only [midpointPsiAP_eq_psiAP_of_not_primePower hj] using HC ha hx hT

/-- At an integer the class containing N has its half jump restored. The
remaining bound is O((N/T)(log²N+log²(q(T+3)))) uniformly in the reduced class. -/
theorem uniform_progression_explicit_formula_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a N : ℕ} [NeZero q], a.Coprime q → ∀ {T : ℝ},
      2 ≤ N → 2 ≤ T → ‖progressionExplicitApproximation q a N T +
        ((if N ≡ a [MOD q] then Λ N/2 else 0 : ℝ) : ℂ) - (psiAP N q a : ℂ)‖ ≤
      C*(((N : ℝ)/T)*((Real.log N)^2+(Real.log ((q : ℝ)*(T+3)))^2)) := by
  obtain ⟨C,hC,HC⟩ := uniform_progression_explicit_formula
  refine ⟨3*C,by positivity,?_⟩
  intro q a N _ ha T hN hT
  have he : progressionExplicitApproximation q a N T +
      ((if N ≡ a [MOD q] then Λ N/2 else 0 : ℝ) : ℂ) - (psiAP N q a : ℂ) =
      progressionExplicitApproximation q a N T - (midpointPsiAP N q a : ℂ) := by
    rw [midpointPsiAP_nat,Complex.ofReal_sub]
    ring
  rw [he]
  exact (HC ha (by exact_mod_cast hN) hT).trans ((mul_le_mul_of_nonneg_left
    (explicitFormulaErrorScale_nat_le q hN (by linarith : 0 < T)) hC.le).trans_eq (by ring))

end AnalyticNumberTheory.PrimeDistribution
