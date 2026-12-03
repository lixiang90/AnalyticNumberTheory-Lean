import AnalyticNumberTheory.PrimeDistribution.InducedCharacterExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.UniformPrimitiveExplicitFormula

/-! # Quantitative sharp explicit formulas for all nonprincipal characters -/

noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The omitted Euler primes cancel from the error itself, including at a half-weight
endpoint. Thus an induced character has exactly the error of its primitive character. -/
theorem nonprincipal_explicit_error_eq_primitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ ≠ 1) (x T : ℝ) :
    let _ := neZero_conductor χ
    characterExplicitApproximation χ x T - midpointPsiChar x χ =
      primitiveCharacterExplicitApproximation χ.primitiveCharacter x T - midpointPsiChar x χ.primitiveCharacter := by
  let _ := neZero_conductor χ
  rw [midpointPsiChar_eq_primitive_sub χ x]
  simp only [characterExplicitApproximation, ite_eq_right hn]
  abel

/-- The finite-height bound for every nonprincipal character depends only on its
primitive conductor, even when the modulus is much larger. -/
theorem uniform_nonprincipal_character_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], ∀ {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → ∀ {x T : ℝ}, 2 ≤ x → 2 ≤ T →
        ‖characterExplicitApproximation χ x T - midpointPsiChar x χ‖ ≤
          C * ((x/T)*((Real.log x)^2 + (Real.log ((χ.conductor : ℝ)*(T+3)))^2) +
            Real.log x * min 1 (x/(T*primePowerCutoffDistance x))) := by
  obtain ⟨C,hC,HC⟩ := uniform_primitive_character_explicit_formula
  refine ⟨C,hC,?_⟩
  intro q _ χ hn x T hx hT
  let _ := neZero_conductor χ
  have hq := three_le_conductor_of_ne_one hn
  rw [nonprincipal_explicit_error_eq_primitive hn]
  exact HC (by omega) χ.primitiveCharacter_isPrimitive hx hT

/-- At an integer the sharp formula recovers the inclusive twisted sum after adding
half of the last twisted von Mangoldt coefficient. The error has a pure 1/T factor. -/
theorem uniform_nonprincipal_character_explicit_formula_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], ∀ {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → ∀ {N : ℕ} {T : ℝ}, 2 ≤ N → 2 ≤ T →
        ‖characterExplicitApproximation χ N T + χ N * (Λ N : ℂ)/2 - psiChar N χ‖ ≤
          C * (((N : ℝ)/T)*((Real.log N)^2 + (Real.log ((χ.conductor : ℝ)*(T+3)))^2)) := by
  obtain ⟨C,hC,HC⟩ := uniform_nonprincipal_character_explicit_formula
  refine ⟨3*C,by positivity,?_⟩
  intro q _ χ hn N T hN hT
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx₀ : (0 : ℝ) < N := by linarith
  have hT₀ : 0 < T := by linarith
  let L := Real.log N
  let B := ((N : ℝ)/T)*(L^2+(Real.log ((χ.conductor : ℝ)*(T+3)))^2)
  have hL : (1/2 : ℝ) ≤ L :=
    (by linarith [Real.log_two_gt_d9] : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hx)
  have hD := one_le_primePowerCutoffDistance_nat hN
  have hdiv : (N : ℝ)/(T*primePowerCutoffDistance N) ≤ (N : ℝ)/T :=
    div_le_div_of_nonneg_left hx₀.le hT₀ (le_mul_of_one_le_right hT₀.le hD)
  have hsm : L * min 1 ((N : ℝ)/(T*primePowerCutoffDistance N)) ≤ 2*B := by
    have hpoly : L ≤ 2*L^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2*L-1) (by linarith : 0 ≤ L)]
    have hb : ((N : ℝ)/T)*L^2 ≤ B := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    calc
      _ ≤ L*((N : ℝ)/T) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hdiv) (by linarith)
      _ ≤ (2*L^2)*((N : ℝ)/T) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 2*(((N : ℝ)/T)*L^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  have he : characterExplicitApproximation χ N T + χ N*(Λ N : ℂ)/2 - psiChar N χ =
      characterExplicitApproximation χ N T - midpointPsiChar N χ := by rw [midpointPsiChar_nat]; ring
  rw [he]
  have H := HC hn hx hT
  exact H.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hsm) hC.le).trans_eq (by dsimp [B,L]; ring))

end AnalyticNumberTheory.PrimeDistribution
