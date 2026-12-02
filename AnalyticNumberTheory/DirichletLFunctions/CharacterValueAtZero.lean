import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepParity

/-! # The value at zero as a period average of incomplete character sums

On least nonnegative representatives the zero residue contributes an
extra correction. For a nonprincipal character both the total weight
and the value at zero vanish, leaving its first moment.
-/

noncomputable section

open Finset HurwitzZeta AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The value at zero of a periodic L-function in terms of its total weight, first moment and zero residue. -/
theorem periodicLFunction_at_zero (F : ZMod q → ℂ) :
    ZMod.LFunction F 0 = (∑ a, F a)/2 - (∑ a : ZMod q, F a * (a.val : ℂ))/q - F 0 := by
  have h (a : ZMod q) : hurwitzZeta (ZMod.toAddCircle a) 0 =
      1/2-(a.val : ℂ)/q-(if a=0 then 1 else 0) := by
    by_cases ha : a=0
    · subst a
      simp [hurwitzZeta_zero, riemannZeta_zero]
      <;> ring
    · have hp : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
      have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      have hr : (a.val : ℝ)/q ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨div_pos (Nat.cast_pos.mpr hp) hq, (div_le_one hq).mpr (by exact_mod_cast a.val_lt.le)⟩
      rw [ZMod.toAddCircle_apply, hurwitzZeta_at_zero hr, ite_eq_right ha]
      simp only [sub_zero, Complex.ofReal_div, Complex.ofReal_natCast]
  simp only [ZMod.LFunction, neg_zero, Complex.cpow_zero, one_mul, h, mul_sub, sum_sub_distrib, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_div, ← mul_div_assoc]

/-- For a nonprincipal character L(0,χ) equals minus its first residue moment divided by q. -/
theorem LFunction_at_zero_eq_neg_first_moment {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    χ.LFunction 0 = -characterResidueMoment χ / q := by
  have hq : q ≠ 1 := by have := three_le_level_of_ne_one hne; omega
  rw [DirichletCharacter.LFunction, periodicLFunction_at_zero, sum_zmod_eq_zero_of_ne_one hne, χ.map_zero' hq]
  simp [characterResidueMoment, neg_div]

/-- The period mean of the incomplete sums of every nonprincipal character is exactly L(0,χ). -/
theorem characterPrefixMean_eq_LFunction_zero {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    characterPrefixMean χ = χ.LFunction 0 :=
  (characterPrefixMean_eq_neg_first_moment hne).trans (LFunction_at_zero_eq_neg_first_moment hne).symm

/-- Even characters of modulus greater than one vanish at s = 0, including the principal character. -/
theorem LFunction_at_zero_of_even {χ : DirichletCharacter ℂ q} (hq : q ≠ 1) (he : χ.Even) :
    χ.LFunction 0 = 0 := by
  change ZMod.LFunction (fun a => χ a) 0 = 0
  rw [ZMod.LFunction_apply_zero_of_even he.to_fun, χ.map_zero' hq, neg_zero, zero_div]

end AnalyticNumberTheory.DirichletLFunctions
