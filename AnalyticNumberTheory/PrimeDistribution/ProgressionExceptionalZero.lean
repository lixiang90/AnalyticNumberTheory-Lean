import AnalyticNumberTheory.DirichletLFunctions.InducingCharacterRecovery
import AnalyticNumberTheory.PrimeDistribution.PageExceptionalExplicitFormula

/-! # A single exceptional character at each level of a Page family -/

noncomputable section

open Complex
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- A nonprincipal real character and a simple real zero in [1/2,1), as used
in the exceptional main term of a progression. -/
structure ProgressionExceptionalZero (q : ℕ) [NeZero q] where
  /-- The selected real character at level q. -/
  character : DirichletCharacter ℂ q
  /-- The real part of the selected zero. -/
  beta : ℝ
  /-- The exceptional character is nonprincipal. -/
  nonprincipal : character ≠ 1
  /-- Every value of the character on a residue class is real. -/
  realCharacter : IsReal character
  /-- The zero is at least one half. -/
  half_le : 1/2 ≤ beta
  /-- The zero lies strictly below one. -/
  lt_one : beta < 1
  /-- The L-function vanishes at the selected real point. -/
  isZero : character.LFunction (beta : ℂ) = 0
  /-- The analytic order of vanishing at this point is one. -/
  simple : characterZeroMultiplicity character (beta : ℂ) = 1

/-- The positive correction to add to the exceptional character's twisted ψ
sum, normalized to vanish at y=1. All other characters have correction zero. -/
def exceptionalCharacterCorrection {q : ℕ} [NeZero q] (Z : Option (ProgressionExceptionalZero q))
    (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ := by
  classical
  exact match Z with
    | none => 0
    | some z => if χ=z.character then (((y^z.beta-1)/z.beta : ℝ) : ℂ) else 0

/-- The principal character always has zero exceptional correction. -/
theorem exceptionalCharacterCorrection_principal {q : ℕ} [NeZero q]
    (Z : Option (ProgressionExceptionalZero q)) (y : ℝ) :
    exceptionalCharacterCorrection Z 1 y = 0 := by
  cases Z with
  | none => rfl
  | some z => simp [exceptionalCharacterCorrection,Ne.symm z.nonprincipal]

/-- At each level one exceptional character suffices simultaneously for every
twist and every partial endpoint. When present, its primitive inducing pair is
the same Page pair chosen for the entire range of moduli. -/
theorem page_character_models :
    ∃ κ A : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ 0 < A ∧ ∀ {x : ℝ}, 2 ≤ x →
      ∃ e : Σ m : ℕ, DirichletCharacter ℂ m, ∀ {q : ℕ} [NeZero q],
      (q : ℝ) ≤ Real.exp (κ*Real.sqrt (Real.log x)) →
      ∃ Z : Option (ProgressionExceptionalZero q),
        (∀ z : ProgressionExceptionalZero q, Z = some z →
          (⟨z.character.conductor,z.character.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = e) ∧
        ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 → ∀ {y : ℝ}, 1 ≤ y → y ≤ x →
          ‖psiChar y χ + exceptionalCharacterCorrection Z χ y‖ ≤
            A*x*Real.exp (-(κ/2)*Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨κ,A,hκ,hκ',hA,HP⟩ := page_psi_exceptional_explicit
  refine ⟨κ,A,hκ,hκ',hA,?_⟩
  intro x hx
  obtain ⟨e,H⟩ := HP hx
  refine ⟨e,?_⟩
  intro q _ hq
  let E := A*x*Real.exp (-(κ/2)*Real.sqrt (Real.log x))
  let Good (χ : DirichletCharacter ℂ q) := ∀ {y : ℝ}, 1 ≤ y → y ≤ x → ‖psiChar y χ‖ ≤ E
  by_cases hall : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → Good χ
  · refine ⟨none,by simp,?_⟩
    intro χ hn y hy hyx
    simpa only [exceptionalCharacterCorrection,add_zero] using hall χ hn hy hyx
  · simp only [not_forall, Classical.not_imp] at hall
    obtain ⟨η,hη,hbad⟩ := hall
    rcases H hq hη with h | ⟨hp,β,hβ,hβ',hr,hz,hm,hmodel⟩
    · exact (hbad h).elim
    · let z : ProgressionExceptionalZero q := ⟨η,β,hη,hr,hβ,hβ',hz,hm⟩
      refine ⟨some z,?_,?_⟩
      · intro w he
        cases he
        exact hp
      · intro χ hn y hy hyx
        by_cases he : χ = η
        · subst χ
          simpa only [exceptionalCharacterCorrection,z,ite_true,eq_self] using hmodel hy hyx
        · have hgood : Good χ := by
            rcases H hq hn with Hχ | ⟨hpair,_⟩
            · exact Hχ
            · exact (he (inducingPair_injective q (hpair.trans hp.symm))).elim
          simpa only [exceptionalCharacterCorrection,z,ite_eq_right he,add_zero] using hgood hy hyx

end AnalyticNumberTheory.PrimeDistribution
