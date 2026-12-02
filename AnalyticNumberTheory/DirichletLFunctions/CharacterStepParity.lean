import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMean
import AnalyticNumberTheory.DirichletLFunctions.ParityLogValues

/-! # Parity of the mean of incomplete character sums

Reflection of an even nonprincipal character cancels its first moment.
For an odd primitive character the first moment gives the inverse
character's value at one, with its Gauss sum as the complex phase.
-/

noncomputable section

open Finset Complex

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- An even nonprincipal character has vanishing first moment on the least nonnegative representatives. -/
theorem characterResidueMoment_eq_zero_of_even (hn : χ ≠ 1) (he : χ.Even) : characterResidueMoment χ = 0 := by
  have hq := three_le_level_of_ne_one hn
  have hterm (a : ZMod q) : χ (-a) * ((-a).val : ℂ) = (q : ℂ)*χ a - χ a*(a.val : ℂ) := by
    by_cases ha : a = 0
    · simp [ha, χ.map_zero' (by omega : q ≠ 1)]
    · let : NeZero a := ⟨ha⟩
      rw [he.eval_neg, ZMod.val_neg_of_ne_zero, Nat.cast_sub a.val_lt.le]
      ring
  have hs := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun a => χ a*(a.val : ℂ))
  change (∑ a : ZMod q, χ (-a)*((-a).val : ℂ)) = ∑ a : ZMod q, χ a*(a.val : ℂ) at hs
  simp_rw [hterm] at hs
  rw [sum_sub_distrib, ← mul_sum, sum_zmod_eq_zero_of_ne_one hn, mul_zero, zero_sub] at hs
  unfold characterResidueMoment
  linear_combination -hs / 2

/-- The mean of the partial-sum step function is zero for every even nonprincipal character. -/
theorem characterPrefixMean_eq_zero_of_even (hn : χ ≠ 1) (he : χ.Even) : characterPrefixMean χ = 0 := by
  rw [characterPrefixMean_eq_neg_first_moment hn, characterResidueMoment_eq_zero_of_even hn he, neg_zero, zero_div]

/-- For an odd primitive character the mean is τ(χ)L(1,χ⁻¹)/(πi). -/
theorem characterPrefixMean_eq_gauss_mul_LFunction_of_odd (hχ : χ.IsPrimitive) (ho : χ.Odd) :
    characterPrefixMean χ = gaussSum χ 1 * (χ⁻¹).LFunction 1 / ((Real.pi : ℂ)*I) := by
  have hn : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one, ho⟩
  have hi : χ⁻¹.Odd := (paritySign_eq_one_iff _).mp (by rw [paritySign_inv]; exact (paritySign_eq_one_iff _).mpr ho)
  have h := LFunction_one_odd_eq_first_moment hχ.inv hi
  rw [inv_inv] at h
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [characterPrefixMean_eq_neg_first_moment hn, h, characterResidueMoment]
  field_simp [gaussSum_one_ne_zero_of_isPrimitive hχ, hq, hπ, I_ne_zero]

end AnalyticNumberTheory.DirichletLFunctions
