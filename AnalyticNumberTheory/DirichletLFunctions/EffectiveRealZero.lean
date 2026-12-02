import AnalyticNumberTheory.DirichletLFunctions.EffectiveQuadraticValue
import AnalyticNumberTheory.DirichletLFunctions.RealZeroValueBound

/-!
# A numerical separation of real character zeros from one

The lower bound at one and a Cauchy bound with constant 72 give an
absolute zero-free interval, also for the possible exceptional character.
-/

open Real Set
namespace AnalyticNumberTheory.DirichletLFunctions

/-- Every real zero of a nonprincipal real character, primitive or induced,
lies at the stated effective distance below one. -/
theorem real_zero_effective_gap {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hr : IsReal χ) (hχ : χ ≠ 1)
    {β : ℝ} (hzero : χ.LFunction (β : ℂ) = 0) :
    1 / (12960 * sqrt q * (log ((q:ℝ)+2))^3) ≤ 1-β := by
  have hl := quadratic_LFunction_one_lower_bound hq ((isReal_iff_sq_eq_one χ).mp hr) hχ
  have H := real_zero_gap_of_value_lower_bound hχ hzero (hl.trans (Complex.re_le_norm _))
  convert H using 1
  ring

end AnalyticNumberTheory.DirichletLFunctions
