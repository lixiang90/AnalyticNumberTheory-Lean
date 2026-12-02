import AnalyticNumberTheory.DirichletLFunctions.AdditiveZetaPrimitivity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The classical Dirichlet functional equation characterizes primitivity

For an arbitrary character, the reflected L-value involves the periodic
zeta combination. Comparing this reflection with the primitive formula
on a horizontal sequence away from the real axis recovers the full
Gauss transform and hence the conductor.
-/

noncomputable section

open Complex Filter
open scoped Real

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The Gamma and parity factors in the reflected Dirichlet L-function, with the Gauss sum kept separate. -/
def characterReflectionFactor (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ)^(s-1) * (2*(Real.pi : ℂ))^(-s) * Gamma s *
    (exp (-(Real.pi : ℂ)*I*s/2) + χ (-1)*exp ((Real.pi : ℂ)*I*s/2))

/-- Reflection at arbitrary level expresses L(1−s,χ) through the additive-zeta combination of χ. -/
theorem LFunction_one_sub_eq_additiveZeta (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (h : q ≠ 1 ∨ s ≠ 1) :
    χ.LFunction (1-s) = characterReflectionFactor χ s * characterAdditiveZeta χ s := by
  have h0 : χ 0 = 0 ∨ s ≠ 1 := h.imp_left χ.map_zero'
  have hneg : ZMod.dft (fun a : ZMod q => χ (-a)) = fun k => gaussSum χ k := by
    rw [ZMod.dft_comp_neg]
    funext k
    rw [dft_eq_gaussSum, neg_neg]
  have hpos : ZMod.dft (fun a => χ a) = (fun k => χ (-1)*gaussSum χ k) := by
    funext k
    rw [dft_eq_gaussSum, gaussSum_neg]
  rw [DirichletCharacter.LFunction, ZMod.LFunction_one_sub _ hs h0, hneg, hpos, periodicLFunction_const_mul,
    characterAdditiveZeta_eq_gaussLFunction χ h, characterReflectionFactor]
  ring

/-- The reflection factor is nonzero in the right half-plane off the real axis. -/
theorem characterReflectionFactor_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hi : s.im ≠ 0) : characterReflectionFactor χ s ≠ 0 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hq))
    (cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hpi)))) (Gamma_ne_zero_of_re_pos hs))
  intro he
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg, norm_mul, norm_char_eq_one_of_isUnit χ isUnit_one.neg, one_mul, norm_exp, norm_exp] at hnorm
  have hre := Real.exp_injective hnorm
  apply hi
  simp [Complex.mul_re, Complex.mul_im] at hre
  rcases mul_eq_zero.mp (show Real.pi*s.im=0 by linarith [hre]) with hπ | hIm
  · exact (Real.pi_ne_zero hπ).elim
  · exact hIm

/-- A character is primitive precisely when its uncompleted L-function obeys the classical
Gauss-weighted reflection identity on Re(s)>1. -/
theorem isPrimitive_iff_LFunction_reflection (χ : DirichletCharacter ℂ q) :
    χ.IsPrimitive ↔ ∀ s : ℂ, 1 < s.re →
      χ.LFunction (1-s) = characterReflectionFactor χ s * (gaussSum χ 1 * (χ⁻¹).LFunction s) := by
  have hreg (s : ℂ) (hs : 1 < s.re) (n : ℕ) : s ≠ -(n : ℂ) := by
    intro h
    simp [h] at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hone (s : ℂ) (hs : 1 < s.re) : s ≠ 1 := fun h => by simp [h] at hs
  constructor
  · intro hp s hs
    rw [LFunction_one_sub_eq_additiveZeta χ (hreg s hs) (.inr (hone s hs)),
      characterAdditiveZeta_of_isPrimitive hp (.inr (hone s hs))]
  · intro H
    let z (n : ℕ) : ℂ := n+2+I
    have hz : Tendsto (fun n => (z n).re) atTop atTop := by
      simpa [z] using (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    apply (characterAdditiveZeta_eventually_eq_iff_isPrimitive χ hz).mp
    apply Eventually.of_forall
    intro n
    have hσ : 1 < (z n).re := by
      norm_num [z]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : (z n).im ≠ 0 := by simp [z]
    have he := H (z n) hσ
    rw [LFunction_one_sub_eq_additiveZeta χ (hreg _ hσ) (.inr (hone _ hσ))] at he
    exact mul_left_cancel₀ (characterReflectionFactor_ne_zero χ (zero_lt_one.trans hσ) hi) he

end AnalyticNumberTheory.DirichletLFunctions
