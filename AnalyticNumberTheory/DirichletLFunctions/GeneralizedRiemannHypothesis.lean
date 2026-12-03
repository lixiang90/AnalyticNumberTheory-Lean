import AnalyticNumberTheory.DirichletLFunctions.ConductorZeros
import AnalyticNumberTheory.RiemannZeta.RiemannHypothesis

/-! # The generalized Riemann hypothesis for Dirichlet L-functions -/

namespace AnalyticNumberTheory.DirichletLFunctions

/-- GRH for Dirichlet characters of every positive level, restricted to
the open critical strip so that Euler factors at an imprimitive level do
not introduce spurious boundary conditions. -/
def GeneralizedRiemannHypothesisProp : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2

/-- GRH may equivalently be tested on primitive characters, including the
conductor-one character. -/
theorem generalizedRiemannHypothesisProp_iff_primitive :
    GeneralizedRiemannHypothesisProp ↔
      ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
        ∀ {s : ℂ}, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2 := by
  constructor
  · intro h d _ χ _ s hs hl hu
    exact h χ hs hl hu
  · intro h q _ χ s hs hl hu
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter hl hu).1
    rw [χ.changeLevel_primitiveCharacter] at he
    exact h χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (he.mp hs) hl hu

/-- The conductor-one specialization gives the Riemann hypothesis for zeta. -/
theorem GeneralizedRiemannHypothesisProp.riemannHypothesisProp (h : GeneralizedRiemannHypothesisProp) :
    AnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp := by
  intro s hs hl hu
  exact h (1 : DirichletCharacter ℂ 1) (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hs) hl hu

end AnalyticNumberTheory.DirichletLFunctions
