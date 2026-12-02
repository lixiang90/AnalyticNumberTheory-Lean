import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! # Reciprocal primes between two real cutoffs

Subtracting the explicit Mertens estimates at two endpoints cancels the
Meissel–Mertens constant. A tangent bound for the logarithm gives an
upper estimate useful when the ratio of the endpoint logarithms varies.
-/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- The harmonic mass of the primes in (y,x] differs from log(log x / log y) by at most 4B/log y. -/
theorem abs_prime_harmonic_interval_sub_log_ratio_le {x y : ℝ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    |(∑ r ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊, (r : ℝ)⁻¹) -
      Real.log (Real.log x / Real.log y)| ≤ 4*mertensOneBound / Real.log y := by
  have hy₀ : 0 < Real.log y := Real.log_pos (by linarith)
  have hx₀ : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hxy
  have h := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) mertensOneBound_pos.le : 0 ≤ 2*mertensOneBound) hy₀ hlog
  obtain ⟨hxl, hxu⟩ := abs_le.mp (abs_mertens_two_sub_le (hy.trans hxy))
  obtain ⟨hyl, hyu⟩ := abs_le.mp (abs_mertens_two_sub_le hy)
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hxy)), Real.log_div hx₀.ne' hy₀.ne']
  have he : 4*mertensOneBound / Real.log y = 2*(2*mertensOneBound / Real.log y) := by ring
  rw [he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A tangent at any positive ratio a yields a linear bound for the prime harmonic interval. -/
theorem prime_harmonic_interval_le_log_tangent {x y a : ℝ} (hy : 2 ≤ y) (hxy : y ≤ x) (ha : 0 < a) :
    (∑ r ∈ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊y⌋₊, (r : ℝ)⁻¹) ≤
      Real.log a + (Real.log x / a - Real.log y + 4*mertensOneBound) / Real.log y := by
  have hy₀ : 0 < Real.log y := Real.log_pos (by linarith)
  have hx₀ : 0 < Real.log x := Real.log_pos (by linarith)
  have ht := Real.log_le_sub_one_of_pos (div_pos (div_pos hx₀ hy₀) ha)
  rw [Real.log_div (div_pos hx₀ hy₀).ne' ha.ne'] at ht
  have hm := (abs_le.mp (abs_prime_harmonic_interval_sub_log_ratio_le hy hxy)).2
  calc
    _ ≤ Real.log a + ((Real.log x / Real.log y)/a - 1) + 4*mertensOneBound / Real.log y := by linarith
    _ = _ := by field_simp [ha.ne', hy₀.ne']; ring

end AnalyticNumberTheory.PrimeDistribution
