import AnalyticNumberTheory.AnalyticTools.CyclotomicLogarithms
import AnalyticNumberTheory.DirichletLFunctions.CyclotomicLogValues

/-! # Log-sine and first-moment formulas for primitive characters

Reflection of a nonzero residue preserves the chord length and negates
its argument. Even and odd characters therefore select different pieces
of the same principal logarithm.
-/

noncomputable section

open Finset Complex
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem gaussSum_mul_LFunction_one_split (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    gaussSum χ⁻¹ 1 * χ.LFunction 1 =
      -(∑ a : ZMod q, χ⁻¹ a * (Real.log (2 * Real.sin (cyclotomicHalfAngle a)) : ℂ)) -
      (∑ a : ZMod q, χ⁻¹ a * ((cyclotomicHalfAngle a - Real.pi / 2 : ℝ) : ℂ)) * I := by
  have hq := three_le_level_of_ne_one hne
  rw [gaussSum_mul_LFunction_one_eq_cyclotomicLog hχ hne, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : a = 0
  · simp [ha, χ⁻¹.map_zero' (by omega : q ≠ 1)]
  · rw [log_one_sub_stdAddChar ha]
    ring

/-- For an even primitive nonprincipal character, L(1,χ) is a Gauss
factor times a finite sum of logarithms of chord lengths. -/
theorem LFunction_one_even_eq_log_sine (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    χ.LFunction 1 =
      -(∑ a : ZMod q, χ⁻¹ a * (Real.log (2 * Real.sin (cyclotomicHalfAngle a)) : ℂ)) /
        gaussSum χ⁻¹ 1 := by
  have hq := three_le_level_of_ne_one hne
  have hi : χ⁻¹.Even := by simpa only [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', inv_eq_one] using he
  have ho : Function.Odd (fun a : ZMod q => χ⁻¹ a * ((cyclotomicHalfAngle a - Real.pi / 2 : ℝ) : ℂ)) := by
    intro a
    dsimp only
    by_cases ha : a = 0
    · simp [ha, χ⁻¹.map_zero' (by omega : q ≠ 1)]
    · rw [hi.eval_neg, cyclotomicHalfAngle_neg ha]
      push_cast
      ring
  rw [eq_div_iff (gaussSum_one_ne_zero_of_isPrimitive hχ.inv), mul_comm,
    gaussSum_mul_LFunction_one_split hχ hne, ho.sum_eq_zero, zero_mul, sub_zero]

private theorem sum_inverse_character_angle (hne : χ ≠ 1) :
    (∑ a : ZMod q, χ⁻¹ a * ((cyclotomicHalfAngle a - Real.pi / 2 : ℝ) : ℂ)) =
      ((Real.pi : ℂ) / q) * ∑ a : ZMod q, χ⁻¹ a * (a.val : ℂ) := by
  have hzero : ∑ a : ZMod q, χ⁻¹ a = 0 :=
    sum_zmod_eq_zero_of_ne_one (inv_ne_one.mpr hne)
  calc
    _ = ∑ a : ZMod q, (((Real.pi : ℂ) / q) * (χ⁻¹ a * (a.val : ℂ)) -
          χ⁻¹ a * ((Real.pi : ℂ) / 2)) := by
      apply sum_congr rfl
      intro a _
      simp only [cyclotomicHalfAngle, ofReal_sub, ofReal_mul, ofReal_div, ofReal_natCast, ofReal_ofNat]
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hzero, zero_mul, sub_zero]

/-- For an odd primitive character, the finite first moment of its inverse
gives the value at one, with the phase -πi/(qτ). -/
theorem LFunction_one_odd_eq_first_moment (hχ : χ.IsPrimitive) (ho : χ.Odd) :
    χ.LFunction 1 =
      (-(Real.pi : ℂ) * I / q * ∑ a : ZMod q, χ⁻¹ a * (a.val : ℂ)) / gaussSum χ⁻¹ 1 := by
  have hne : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one, ho⟩
  have hq := three_le_level_of_ne_one hne
  have hi : χ⁻¹.Odd := (paritySign_eq_one_iff _).mp (by rw [paritySign_inv]; exact (paritySign_eq_one_iff _).mpr ho)
  have hf : Function.Odd (fun a : ZMod q => χ⁻¹ a * (Real.log (2 * Real.sin (cyclotomicHalfAngle a)) : ℂ)) := by
    intro a
    dsimp only
    by_cases ha : a = 0
    · simp [ha, χ⁻¹.map_zero' (by omega : q ≠ 1)]
    · rw [hi.eval_neg, cyclotomicHalfAngle_neg ha, Real.sin_pi_sub, neg_mul]
  rw [eq_div_iff (gaussSum_one_ne_zero_of_isPrimitive hχ.inv), mul_comm,
    gaussSum_mul_LFunction_one_split hχ hne, hf.sum_eq_zero, sum_inverse_character_angle hne]
  ring

end AnalyticNumberTheory.DirichletLFunctions
