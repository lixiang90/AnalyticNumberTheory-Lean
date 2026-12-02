import AnalyticNumberTheory.DirichletLFunctions.InducingOrthogonality

/-! # Energy of linear combinations of primitive inducers

The squared lengths of the orthogonal rows depend on the conductor.
The principal inducer is constant, so it has the largest possible
squared length, equal to the ambient modulus.
-/

noncomputable section

open Finset
open scoped Classical ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Parseval's identity for a linear combination of the primitive inducers of the characters modulo q. -/
theorem sum_sq_norm_inducingValue_combination (b : DirichletCharacter ℂ q → ℂ) :
    (∑ x : ZMod q, ‖∑ χ, b χ * inducingValue χ x‖^2) =
      ∑ χ, ‖b χ‖^2 * (((q/χ.conductor)*χ.conductor.totient : ℕ) : ℝ) := by
  let W (χ : DirichletCharacter ℂ q) := q/χ.conductor*χ.conductor.totient
  let F (x : ZMod q) := ∑ χ, b χ * inducingValue χ x
  have hgram (χ ψ : DirichletCharacter ℂ q) :
      ∑ x : ZMod q, inducingValue χ x * conj (inducingValue ψ x) =
        if χ=ψ then (W χ : ℂ) else 0 := by
    by_cases h : χ=ψ
    · subst ψ
      simp [W, sum_inducingValue_mul_conj_self]
    · simp [h, sum_inducingValue_mul_conj_of_ne h]
  have hrow (x : ZMod q) : F x * conj (F x) =
      ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (b χ * conj (b ψ)) * (inducingValue χ x * conj (inducingValue ψ x)) := by
    dsimp only [F]
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [mul_sum]
    apply sum_congr rfl
    intro ψ _
    rw [map_mul]
    ring
  have hsum : ∑ x, F x * conj (F x) = ∑ χ, (b χ * conj (b χ)) * (W χ : ℂ) := by
    simp_rw [hrow]
    rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    rw [sum_comm]
    simp_rw [← mul_sum, hgram]
    simp [mul_ite]
  have hre := congrArg Complex.re hsum
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    using hre

/-- The full-period energy is at most q times the squared norm of the coefficients. -/
theorem sum_sq_norm_inducingValue_combination_le (b : DirichletCharacter ℂ q → ℂ) :
    (∑ x : ZMod q, ‖∑ χ, b χ * inducingValue χ x‖^2) ≤ (q : ℝ)*∑ χ, ‖b χ‖^2 := by
  rw [sum_sq_norm_inducingValue_combination, mul_sum]
  apply sum_le_sum
  intro χ _
  rw [mul_comm (q : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast (Nat.mul_le_mul_left (q/χ.conductor) (Nat.totient_le χ.conductor)).trans_eq
    (Nat.div_mul_cancel χ.conductor_dvd_level)

end AnalyticNumberTheory.DirichletLFunctions
