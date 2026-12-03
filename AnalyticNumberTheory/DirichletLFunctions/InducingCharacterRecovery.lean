import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Recovering a character from its primitive inducing pair -/

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At a fixed level a primitive inducing pair recovers its character by change
of level. Equality in the dependent pair transports both conductor and character. -/
theorem recover_character_of_inducing_pair {q d : ℕ} (hdq : d ∣ q)
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ d}
    (he : (⟨χ.conductor,χ.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m) = ⟨d,ψ⟩) :
    χ = ψ.changeLevel hdq := by
  let recover := fun z : Σ m : ℕ, DirichletCharacter ℂ m =>
    if h : z.1 ∣ q then z.2.changeLevel h else 1
  have h := congrArg recover he
  simpa only [recover,dif_pos χ.conductor_dvd_level,dif_pos hdq,χ.changeLevel_primitiveCharacter] using h

/-- At most one character of a fixed level can come from a prescribed primitive
inducing pair. -/
theorem inducingPair_injective (q : ℕ) :
    Function.Injective (fun χ : DirichletCharacter ℂ q =>
      (⟨χ.conductor,χ.primitiveCharacter⟩ : Σ m : ℕ, DirichletCharacter ℂ m)) := by
  intro χ ψ he
  exact (recover_character_of_inducing_pair ψ.conductor_dvd_level he).trans ψ.changeLevel_primitiveCharacter

end AnalyticNumberTheory.DirichletLFunctions
