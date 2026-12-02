import AnalyticNumberTheory.AnalyticTools.CyclicPrefixSawtooth
import AnalyticNumberTheory.AnalyticTools.PeriodicStepLimits
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMean

/-! # The jump of an incomplete character sum

The inclusive sum is right-continuous. The symmetric value subtracts
half the character at each mesh point and agrees with the inclusive sum
everywhere else. Both formulas allow arbitrary real arguments.
-/

noncomputable section

open Finset Function AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Mean of the left and right limits of the inclusive character sum in the normalized variable. -/
def characterSummatoryMidpoint (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  (leftLim (characterSummatoryStep χ) y + rightLim (characterSummatoryStep χ) y)/2

/-- Subtracting the character-weighted sawtooth translates from the mean gives the inclusive sum. -/
theorem characterSummatoryStep_eq_sawtooth {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (y : ℝ) :
    characterSummatoryStep χ y = characterPrefixMean χ -
      ∑ a : ZMod q, χ a * (sawtooth (y-(a.val : ℝ)/q) : ℂ) := by
  rw [characterPrefixMean_eq_neg_first_moment hne, characterSummatoryStep]
  simp_rw [characterSum_Icc_eq_cyclicPrefix_next hne]
  exact residueStep_cyclicPrefix_eq_sawtooth _ (sum_zmod_eq_zero_of_ne_one hne) y

/-- At a mesh point the midpoint value omits half the last character term; off the mesh it is the inclusive sum. -/
theorem characterSummatoryMidpoint_eq_step_sub_half {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (y : ℝ) :
    characterSummatoryMidpoint χ y = characterSummatoryStep χ y -
      (if ∃ m : ℤ, (q : ℝ)*y = m then χ (⌊(q : ℝ)*y⌋ : ZMod q)/2 else 0) := by
  change residueStepMidpoint (fun a : ZMod q => ∑ n ∈ Icc 1 a.val, χ n) y =
    residueStep (fun a : ZMod q => ∑ n ∈ Icc 1 a.val, χ n) y - _
  simp_rw [characterSum_Icc_eq_cyclicPrefix_next hne]
  rw [residueStepMidpoint_eq_cells, residueStep]
  by_cases h : ∃ m : ℤ, (q : ℝ)*y = m
  · rw [ite_eq_left h]
    obtain ⟨m, hm⟩ := h
    simp only [hm, Int.floor_intCast, Int.ceil_intCast, Int.cast_sub, Int.cast_one, sub_add_cancel]
    have hz : (∑ n ∈ range q, χ n) = 0 := by simp [sum_range_eq, hne]
    rw [cyclicPrefix_add_one _ hz]
    ring
  · have hc := (Int.ceil_eq_floor_add_one_iff_notMem ((q : ℝ)*y)).mpr
      (fun ⟨m, hm⟩ => h ⟨m, hm.symm⟩)
    rw [ite_eq_right h, hc, add_sub_cancel_right, sub_zero]
    ring

end AnalyticNumberTheory.DirichletLFunctions
