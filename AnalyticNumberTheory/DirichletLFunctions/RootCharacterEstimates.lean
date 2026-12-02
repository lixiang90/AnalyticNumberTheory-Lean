import AnalyticNumberTheory.DirichletLFunctions.RootCharacterConvolution
import AnalyticNumberTheory.DirichletLFunctions.PolyaTruncation
import AnalyticNumberTheory.AnalyticTools.Summation.DyadicBlocks

/-! # Partial sums of reciprocal square roots with character weights

The untwisted partial sum has a constant secondary term and a remainder
at scale 1/√x. Character sums over intervals, together with the harmonic
tail of L(1,χ), give the complementary estimates for hyperbola summation.
-/

noncomputable section

open Finset Real Complex
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

private theorem rpow_neg_half {t : ℝ} (ht : 0 ≤ t) : t ^ (-(1/2 : ℝ)) = (Real.sqrt t)⁻¹ := by
  rw [Real.rpow_neg ht, Real.sqrt_eq_rpow]

/-- The partial sum of 1/√n over a real cutoff has a constant term and an
error of size at most 1/√x. -/
theorem norm_partialSum_reciprocalRoot_sub_le {x : ℝ} (hx : 1 ≤ x) :
    ‖partialSum reciprocalRoot x - ((2 * Real.sqrt x + powerSumConstant (1/2) : ℝ) : ℂ)‖ ≤
      (Real.sqrt x)⁻¹ := by
  have h := abs_sum_rpow_neg_sub_le_of_pos (α := 1/2) (by norm_num) (by norm_num) hx
  have he : 1 - (1/2 : ℝ) = 1/2 := by norm_num
  rw [he, ← Real.sqrt_eq_rpow, rpow_neg_half (by linarith)] at h
  simp_rw [rpow_neg_half (Nat.cast_nonneg _)] at h
  rw [show partialSum reciprocalRoot x = ((∑ n ∈ Icc 1 ⌊x⌋₊, (Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) by
    simp only [partialSum, reciprocalRoot, Complex.ofReal_sum],
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  convert h using 2
  ring

/-- Sum of the norms of the reciprocal-root weights through a real cutoff. -/
theorem sum_norm_reciprocalRoot_le (x : ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ‖reciprocalRoot n‖ ≤ 2 * Real.sqrt ⌊x⌋₊ := by
  simpa only [reciprocalRoot, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using
    AnalyticNumberTheory.AnalyticTools.Summation.sum_Icc_inv_sqrt_le ⌊x⌋₊

/-- A truncated character sum with reciprocal-root weight decays according
to its lower endpoint, uniformly in the upper endpoint. -/
theorem norm_partialSum_char_root_sub_le {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {x y : ℝ} (hxy : x ≤ y) :
    ‖partialSum (fun n : ℕ => χ n * reciprocalRoot n) y -
      partialSum (fun n : ℕ => χ n * reciprocalRoot n) x‖ ≤
      (4 * Real.sqrt q * Real.log q) / Real.sqrt ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  let w (n : ℕ) := χ n * reciprocalRoot n
  have hs := sum_Ioc_consecutive w (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
  rw [partialSum_eq_sum_Ioc, partialSum_eq_sum_Ioc, ← hs, add_sub_cancel_left]
  have h := norm_sum_Ioc_char_div_rpow_le hq hχ (σ := 1/2) (by norm_num) ⌊x⌋₊ ⌊y⌋₊
  simp_rw [rpow_neg_half (Nat.cast_nonneg _)] at h
  simpa only [w, reciprocalRoot, div_eq_mul_inv] using h

/-- Uniform bound on the initial weighted character sum, including empty ranges. -/
theorem norm_partialSum_char_root_le {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖partialSum (fun n : ℕ => χ n * reciprocalRoot n) x‖ ≤ 4 * Real.sqrt q * Real.log q := by
  simpa [partialSum] using norm_partialSum_char_root_sub_le hq hχ hx

/-- The harmonic partial sum differs from L(1,χ) by at most 4√q log(q)/(⌊x⌋+1). -/
theorem norm_LFunction_one_sub_harmonic_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    ‖χ.LFunction 1 - ∑ n ∈ Icc 1 ⌊x⌋₊, χ n / (n : ℂ)‖ ≤
      (4 * Real.sqrt q * Real.log q) / ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  have h := norm_LFunction_sub_polynomial_polya hq hχ (s := 1) (by norm_num) ⌊x⌋₊
  simpa only [dirichletPoly, Complex.one_re, norm_one, div_one, mul_one, Complex.cpow_neg_one,
    Real.rpow_neg_one, div_eq_mul_inv, inv_one, one_mul, mul_one] using h

end AnalyticNumberTheory.DirichletLFunctions
