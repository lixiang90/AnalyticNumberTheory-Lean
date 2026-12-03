import AnalyticNumberTheory.PrimeDistribution.SharpCharacterExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.MidpointConductorReduction
import AnalyticNumberTheory.PrimeDistribution.SharpExplicitFormula

/-! # The exact zero formula at arbitrary character level, including the principal character -/

noncomputable section

open Complex Filter
open scoped Topology Classical
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- Height truncation for an arbitrary character. The principal branch uses the zeta zeros;
the nonprincipal branch uses the inducing primitive L-function. The last finite sum in
either branch removes the Euler primes that are absent at the given level. -/
def characterExplicitApproximation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  let _ := neZero_conductor χ
  if χ = 1 then
    (x : ℂ) - sharpZetaZeroSum x T - Complex.log (2 * (Real.pi : ℂ)) -
      (Real.log (1 - (x ^ 2)⁻¹) : ℂ) / 2 - omittedMidpointPrimePowers x q (fun _ => 1)
  else
    let ψ := χ.primitiveCharacter
    show ℂ from -sharpCharacterZeroSum ψ x T - characterOriginConstant ψ -
      (1 - (parityExp ψ : ℂ)) * (Real.log x : ℂ) + (characterTrivialZeroTerm ψ x : ℂ) -
      omittedMidpointPrimePowers x q (fun n => ψ n)

/-- The exact midpoint explicit formula for every positive modulus and every character,
with symmetric truncation of the primitive zero sum at arbitrary real heights. -/
theorem tendsto_characterExplicitApproximation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 < x) :
    Tendsto (characterExplicitApproximation χ x) atTop (𝓝 (midpointPsiChar x χ)) := by
  let _ := neZero_conductor χ
  change Tendsto (fun T => characterExplicitApproximation χ x T) atTop _
  by_cases hn : χ = 1
  · subst χ
    rw [midpointPsiChar_one_eq_midpointPsi_sub]
    simpa only [characterExplicitApproximation,ite_true,eq_self] using
      (tendsto_explicit_formula_midpointPsi hx).sub_const (omittedMidpointPrimePowers x q (fun _ => 1))
  · have hq' := three_le_conductor_of_ne_one hn
    have H := tendsto_explicit_formula_midpointPsiChar χ.primitiveCharacter_isPrimitive (by omega) hx
    rw [midpointPsiChar_eq_primitive_sub χ x]
    simpa only [characterExplicitApproximation,ite_eq_right hn] using
      H.sub_const (omittedMidpointPrimePowers x q (fun n => χ.primitiveCharacter n))

end AnalyticNumberTheory.PrimeDistribution
