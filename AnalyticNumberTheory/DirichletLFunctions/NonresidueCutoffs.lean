import AnalyticNumberTheory.DirichletLFunctions.NonresiduePrimeDivisors
import AnalyticNumberTheory.PrimeDistribution.PrimeHarmonicIntervals

/-! # Finite cutoff criteria for the least quadratic nonresidue

A small reciprocal prime sum is incompatible with the lower bound for
the number of nonresidues in the first period. The tangent form of
Mertens' theorem gives a sufficient condition using real logarithms.
-/

noncomputable section

open Finset AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- If the prime harmonic sum is sufficiently below one half, a nonresidue occurs by Y. -/
theorem leastQuadraticNonresidue_le_of_prime_harmonic (hp : p ≠ 2) {X Y : ℕ} (hX : X < p)
    (hm : Real.sqrt p * Real.log p ≤ (X : ℝ) *
      (1 - 2*(∑ r ∈ Nat.primesLE X \ Nat.primesLE Y, (r : ℝ)⁻¹))) :
    leastQuadraticNonresidue p hp ≤ Y := by
  by_contra! hY
  have hl := (abs_lt.mp (legendreCount_discrepancy_of_lt hp hX).2).1
  have hu := legendreCount_nonresidues_le_prime_harmonic hp hY X
  linarith

/-- A sufficient finite criterion using the logarithms of real cutoffs x and y. -/
theorem leastQuadraticNonresidue_le_of_log_cutoffs (hp : p ≠ 2) {x y L : ℝ}
    (hy : 2 ≤ y) (hxy : y ≤ x) (hx : ⌊x⌋₊ < p) (hL : 0 < L) (hyL : Real.log y ≤ L)
    (hgap : Real.log x / Real.exp (1/2) - Real.log y + 4*mertensOneBound ≤ -1)
    (hlen : Real.sqrt p * Real.log p * L ≤ 2*(⌊x⌋₊ : ℝ)) :
    leastQuadraticNonresidue p hp ≤ ⌊y⌋₊ := by
  have hy₀ : 0 < Real.log y := Real.log_pos (by linarith)
  have hm := prime_harmonic_interval_le_log_tangent hy hxy (Real.exp_pos (1/2))
  rw [Real.log_exp] at hm
  have hg := div_le_div_of_nonneg_right hgap hy₀.le
  have hi := one_div_le_one_div_of_le hy₀ hyL
  have hratio : 2/L ≤ 1 - 2*(∑ r ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊, (r : ℝ)⁻¹) := by
    rw [neg_div] at hg
    have he : 2/L = 2*(1/L) := by ring
    rw [he]
    linarith
  apply leastQuadraticNonresidue_le_of_prime_harmonic hp hx
  calc
    _ ≤ 2*(⌊x⌋₊ : ℝ)/L := (le_div_iff₀ hL).mpr hlen
    _ = (⌊x⌋₊ : ℝ)*(2/L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)

end AnalyticNumberTheory.DirichletLFunctions
