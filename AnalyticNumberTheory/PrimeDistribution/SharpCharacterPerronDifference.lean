import AnalyticNumberTheory.ExponentialSums.PrimeContourDecomposition
import AnalyticNumberTheory.DirichletSeries.LogarithmicCutoffDifferences

/-! # Recovering sharp twisted prime sums from two absolutely convergent contours -/

noncomputable section
open Complex Finset MeasureTheory
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.ExponentialSums
open scoped ArithmeticFunction.vonMangoldt
namespace AnalyticNumberTheory.PrimeDistribution

/-- All cutoffs with integer part at most X may use the same tail polynomials.
Extra products beyond the physical endpoint make zero contribution after inversion. -/
theorem logSmoothedPsiChar_two_contours_fixed {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {U V X : ℕ} (hV : 1 ≤ V)
    {x : ℝ} (hx : 0 < x) (hX : ⌊x⌋₊ ≤ X) :
    let E := primeContourRegularPart χ U V
    let B := primeContourTailPart χ U V X
    Integrable (logPerronTrace E (1/2) x) ∧ Integrable (logPerronTrace B 1 x) ∧
      logSmoothedPsiChar χ x = logPerronIntegral E (1/2) x + logPerronIntegral B 1 x := by
  intro E B
  obtain ⟨hE,_,H⟩ := logSmoothedPsiChar_two_contours hq hχ (U := U) hV hx
  let a (n : ℕ) := (vaughanTypeIICoeff U n : ℂ)
  let b (n : ℕ) := (Λ n : ℂ)
  have larger := logPerron_intervalCharacter_product χ a b U (X/V) V X (by norm_num : (0 : ℝ) < 1) hx
  have orig := logPerron_intervalCharacter_product χ a b U (⌊x⌋₊/V) V ⌊x⌋₊ (by norm_num : (0 : ℝ) < 1) hx
  refine ⟨hE,larger.1,H.trans (congrArg (logPerronIntegral E (1/2) x + ·) ?_)⟩
  rw [show logPerronIntegral (primeContourTailPart χ U V ⌊x⌋₊) 1 x = _ from orig.2,
    show logPerronIntegral B 1 x = _ from larger.2]
  simp only [min_eq_right (Nat.div_le_self _ _), min_eq_right ((Nat.div_le_self _ _).trans hX)]
  apply sum_subset (Ioc_subset_Ioc_right (Nat.div_le_div_right hX))
  intro d hd hout
  have hl : ⌊x⌋₊/V < d := by
    have := (mem_Ioc.mp hd).1
    simp only [mem_Ioc,not_and_or,not_le] at hout
    omega
  have hd₀ : 0 < d := (Nat.zero_le U).trans_lt (mem_Ioc.mp hd).1
  have hh : ⌊x⌋₊/d ≤ V := ((Nat.div_lt_iff_lt_mul hd₀).2 (by
    simpa only [mul_comm V d] using (Nat.div_lt_iff_lt_mul hV).1 hl)).le
  simp [Ioc_eq_empty_of_le hh]

/-- The difference over a half-step gives an exact sharp prime sum with a
single pair of polynomial cutoffs for every integer N ≤ X. -/
theorem psiChar_eq_two_contour_difference {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {U V X N : ℕ} (hV : 1 ≤ V) (hN : 1 ≤ N) (hNX : N ≤ X) :
    let E := primeContourRegularPart χ U V
    let B := primeContourTailPart χ U V X
    psiChar N χ = ((logPerronIntegral E (1/2) (N+1/2)-logPerronIntegral E (1/2) N) +
      (logPerronIntegral B 1 (N+1/2)-logPerronIntegral B 1 N))/(Real.log (1+1/(2*(N : ℝ))) : ℂ) := by
  intro E B
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy : 0 < (N : ℝ)+1/2 := by positivity
  have hf : ⌊(N : ℝ)+1/2⌋₊ = N := by rw [Nat.floor_eq_iff hy.le]; constructor <;> linarith
  have H := logWeightedSum_half_step (fun n : ℕ => χ n * (Λ n : ℂ)) hN
  change (∑ n ∈ Icc 1 N, χ n * (Λ n : ℂ)) =
    (logSmoothedPsiChar χ (N+1/2)-logSmoothedPsiChar χ N)/(Real.log (1+1/(2*(N : ℝ))) : ℂ) at H
  rw [(logSmoothedPsiChar_two_contours_fixed hq hχ (U := U) hV hy (hf.le.trans hNX)).2.2,
    (logSmoothedPsiChar_two_contours_fixed hq hχ (U := U) hV hp ((Nat.floor_natCast N).le.trans hNX)).2.2] at H
  rw [psiChar, Nat.floor_natCast]
  convert H using 1
  ring

end AnalyticNumberTheory.PrimeDistribution
