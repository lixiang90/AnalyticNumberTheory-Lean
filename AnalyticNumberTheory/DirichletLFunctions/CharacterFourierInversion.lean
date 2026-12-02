import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierHarmonics
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMidpoint

/-! # Pointwise symmetric Fourier inversion for incomplete character sums

For any nonprincipal character the ordinary symmetric partial sums of
its actual Fourier coefficients converge everywhere. At normalized mesh
points the value contains half the last character, even for negative
arguments and even when the point is not a genuine jump.
-/

noncomputable section

open Filter Finset Complex AddCircle AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.ExponentialSums
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The paired Gauss polynomial is the symmetric partial sum of the integral Fourier coefficients. -/
theorem characterFourierPartialSum_eq_coefficients (hne : χ ≠ 1) (H : ℕ) (y : ℝ) :
    characterFourierPartialSum χ H y =
      fourierCoeffOn (a := 0) (b := 1) zero_lt_one (characterSummatoryStep χ) 0 + ∑ n ∈ Ioc 0 H,
      (fourierCoeffOn (a := 0) (b := 1) zero_lt_one (characterSummatoryStep χ) (n : ℤ) * e ((n : ℝ)*y) +
       fourierCoeffOn (a := 0) (b := 1) zero_lt_one (characterSummatoryStep χ) (-(n : ℤ)) * e (-(n : ℝ)*y)) := by
  rw [characterFourierPartialSum, fourierCoeffOn_characterSummatoryStep_zero]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
  rw [fourierCoeffOn_characterSummatoryStep hne hn', fourierCoeffOn_characterSummatoryStep hne (neg_ne_zero.mpr hn')]
  simp only [Int.cast_natCast, Int.cast_neg, neg_neg, mul_neg, div_neg]
  ring

/-- The midpoint of the character sum is the midpoint of the inclusive cyclic prefix staircase. -/
theorem characterSummatoryMidpoint_eq_cyclicPrefix (hne : χ ≠ 1) (y : ℝ) :
    characterSummatoryMidpoint χ y = residueStepMidpoint (fun a => cyclicPrefix (fun n => χ n) (a+1)) y := by
  change residueStepMidpoint (fun a : ZMod q => ∑ n ∈ Icc 1 a.val, χ n) y = _
  simp_rw [characterSum_Icc_eq_cyclicPrefix_next hne]

/-- The ordinary symmetric Fourier sums of a nonprincipal character staircase converge at every point to its midpoint. -/
theorem tendsto_characterFourierPartialSum (hne : χ ≠ 1) (y : ℝ) :
    Tendsto (fun H => characterFourierPartialSum χ H y) atTop (𝓝 (characterSummatoryMidpoint χ y)) := by
  rw [characterSummatoryMidpoint_eq_cyclicPrefix hne]
  exact (tendsto_cyclicPrefixSineApprox _ (sum_zmod_eq_zero_of_ne_one hne) y).congr
    fun H => (characterFourierPartialSum_eq_sineApprox hne H y).symm

/-- A finite symmetric cutoff has a pointwise error bound in terms of the distances to the residue mesh. -/
theorem norm_characterFourierPartialSum_sub_midpoint_le (hne : χ ≠ 1) (H : ℕ) (y : ℝ) :
    ‖characterFourierPartialSum χ H y - characterSummatoryMidpoint χ y‖ ≤
      ∑ a : ZMod q, 6/(1+(H : ℝ)*distToInt (y-(a.val : ℝ)/q)) := by
  rw [characterFourierPartialSum_eq_sineApprox hne, characterSummatoryMidpoint_eq_cyclicPrefix hne]
  refine (norm_cyclicPrefixSineApprox_sub_midpoint_le _ (sum_zmod_eq_zero_of_ne_one hne) H y).trans ?_
  exact sum_le_sum fun a _ => mul_le_of_le_one_left
    (div_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg H) (distToInt_nonneg _))))
    (χ.norm_le_one a)

end AnalyticNumberTheory.DirichletLFunctions
