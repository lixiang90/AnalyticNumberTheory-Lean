import AnalyticNumberTheory.AnalyticTools.PeriodicStepMean
import AnalyticNumberTheory.AnalyticTools.Summation.CumulativeMoments
import AnalyticNumberTheory.DirichletLFunctions.CharacterHalfIntervals
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Mean of the periodic character-sum step function

Use the value of the inclusive character sum at each mesh point and
extend it constantly to the right. Its integral is the average of the
mesh values and, for a nonprincipal character, a finite first moment.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ}

/-- The one-periodic extension of the inclusive character sums from the first period. -/
def characterSummatoryStep (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  residueStep (fun a : ZMod q => ∑ n ∈ Icc 1 a.val, χ n)

/-- The extension of the character partial sums has period one in the normalized variable. -/
theorem characterSummatoryStep_periodic (χ : DirichletCharacter ℂ q) :
    Function.Periodic (characterSummatoryStep χ) 1 := residueStep_periodic _

variable [NeZero q]

/-- The value on the n-th cell of its first period is the sum from one to n, including n. -/
theorem characterSummatoryStep_on_cell (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n < q) {y : ℝ}
    (hy : y ∈ Set.Ico ((n : ℝ)/q) (((n : ℝ)+1)/q)) :
    characterSummatoryStep χ y = ∑ m ∈ Icc 1 n, χ m := by
  have h := residueStep_eq_on_cell (fun a : ZMod q => ∑ m ∈ Icc 1 a.val, χ m) (n : ℤ)
    (y := y) (by simpa only [Int.cast_natCast] using hy)
  simpa only [characterSummatoryStep, Int.cast_natCast, ZMod.val_natCast_of_lt hn] using h

/-- Mean over a full period of the character-sum step function. -/
def characterPrefixMean (χ : DirichletCharacter ℂ q) : ℂ :=
  ∫ y in (0 : ℝ)..1, characterSummatoryStep χ y

/-- The integral mean equals the average of the cumulative sums at the mesh points. -/
theorem characterPrefixMean_eq_grid (χ : DirichletCharacter ℂ q) :
    characterPrefixMean χ = (q : ℂ)⁻¹ * ∑ a : ZMod q, ∑ n ∈ Icc 1 a.val, χ n :=
  integral_residueStep _

/-- The inclusive sum ending at a equals the cyclic prefix at a+1 for every nonprincipal character. -/
theorem characterSum_Icc_eq_cyclicPrefix_next {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) (a : ZMod q) :
    (∑ n ∈ Icc 1 a.val, χ n) = cyclicPrefix (fun n => χ n) (a+1) := by
  have hz : (∑ n ∈ range q, χ n) = 0 := by simp [sum_range_eq, hn]
  have hI : (range (a.val+1)).erase 0 = Icc 1 a.val := by
    ext n
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [cyclicPrefix_add_one _ hz, ← hI, sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos _)),
    Nat.cast_zero, χ.map_zero' (by have := three_le_level_of_ne_one hn; omega), sub_zero,
    sum_range_succ, ZMod.natCast_zmod_val]
  rfl

/-- For every nonprincipal character the integral mean is minus its first moment divided by q. -/
theorem characterPrefixMean_eq_neg_first_moment {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    characterPrefixMean χ = -characterResidueMoment χ / q := by
  have hz : (∑ n ∈ range q, χ n) = 0 := by simp [sum_range_eq, hn]
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (cyclicPrefix (fun n => χ n))
  change (∑ a : ZMod q, cyclicPrefix (fun n => χ n) (a+1)) = ∑ a : ZMod q, cyclicPrefix (fun n => χ n) a at hshift
  rw [characterPrefixMean_eq_grid]
  simp_rw [characterSum_Icc_eq_cyclicPrefix_next hn]
  rw [hshift, sum_cyclicPrefix_eq_neg_first_moment _ hz, characterResidueMoment]
  simp only [mul_comm (χ _), div_eq_mul_inv, mul_neg, neg_mul]
  ring

end AnalyticNumberTheory.DirichletLFunctions
