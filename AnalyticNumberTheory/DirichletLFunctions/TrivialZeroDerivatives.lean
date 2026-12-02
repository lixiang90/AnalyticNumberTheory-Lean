import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalSpecialDerivatives
import AnalyticNumberTheory.DirichletLFunctions.ZeroExpansion

/-! # Trivial zeros of Dirichlet L-functions

At a parity-forced zero, differentiating the reciprocal real-place
Gamma factor leaves the value of the completed L-function. This gives
the exact derivative and, for a primitive character, a simple zero.
-/

noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- At a parity-forced zero the derivative is the completed value times the reciprocal Gamma derivative. -/
theorem hasDerivAt_LFunction_trivial_zero (χ : DirichletCharacter ℂ q) (hq : q ≠ 1) (n : ℕ) :
    let z : ℂ := -(2*(n : ℂ)+parityExp χ)
    HasDerivAt χ.LFunction
      (χ.completedLFunction z * (((-1 : ℂ)^n * (n.factorial : ℂ))/(2*(Real.pi : ℂ)^n))) z := by
  intro z
  have hz : z + parityExp χ = -(2*(n : ℂ)) := by dsimp [z]; ring
  have h1 : z ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp [z] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (parityExp χ)]
  have hG := hasDerivAt_invGammaReal_neg_two_mul n
  rw [← hz] at hG
  have hcomp := hG.comp z ((hasDerivAt_id z).add_const (parityExp χ : ℂ))
  have hL := (χ.differentiableAt_completedLFunction z (.inr hq) (.inl h1)).hasDerivAt
  have he : χ.LFunction = fun w => χ.completedLFunction w * (Gammaℝ (w+parityExp χ))⁻¹ := by
    funext w
    rw [LFunction_eq_completed_div_gammaFactor χ w (.inr hq), gammaFactor_eq_Gammaℝ, div_eq_mul_inv]
  have hzero : Gammaℝ (z+parityExp χ) = 0 := Gammaℝ_eq_zero_iff.mpr ⟨n, hz⟩
  rw [he]
  simpa only [Function.comp_apply, id_eq, hzero, inv_zero, mul_zero, zero_add, mul_one] using
    hL.fun_mul hcomp

/-- Every parity-forced zero of a primitive character of level at least two has analytic order exactly one. -/
theorem analyticOrderAt_LFunction_trivial_zero {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (hq : 2 ≤ q) (n : ℕ) :
    analyticOrderAt χ.LFunction (-(2*(n : ℂ)+parityExp χ)) = 1 := by
  let z : ℂ := -(2*(n : ℂ)+parityExp χ)
  have hq1 : q ≠ 1 := by omega
  have hσ : z.re ≤ 0 := by
    have hr : z.re = -(2*(n : ℝ)+(parityExp χ : ℝ)) := by simp [z, Complex.mul_re]
    rw [hr]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (parityExp χ)]
  have hL := completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq hσ
  have hA := (differentiable_LFunction_of_ne_one (isPrimitive_ne_one hp hq)).analyticAt z
  apply hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · rw [LFunction_eq_completed_div_gammaFactor χ z (.inr hq1),
      (gammaFactor_eq_zero_iff χ z).mpr ⟨n, rfl⟩, div_zero]
  · rw [(hasDerivAt_LFunction_trivial_zero χ hq1 n).deriv]
    exact mul_ne_zero hL (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) (mul_ne_zero two_ne_zero
      (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero))))

/-- All zeros of a primitive character of level at least two are its parity-forced zeros and its critical-strip zeros. -/
theorem isPrimitive_LFunction_eq_zero_iff {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (hq : 2 ≤ q) (s : ℂ) : χ.LFunction s = 0 ↔
      (∃ n : ℕ, s = -(2*(n : ℂ)+parityExp χ)) ∨ s ∈ CriticalStripZerosL χ := by
  have hq1 : q ≠ 1 := by omega
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inr hq1), div_eq_zero_iff,
    gammaFactor_eq_zero_iff, completedLFunction_eq_zero_iff_criticalStrip hp hq, or_comm]

end AnalyticNumberTheory.DirichletLFunctions
