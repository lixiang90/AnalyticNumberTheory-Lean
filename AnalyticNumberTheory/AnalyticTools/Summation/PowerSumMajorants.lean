import AnalyticNumberTheory.AnalyticTools.Summation.Abel

/-! # Finite power sums close to the harmonic exponent -/

open Finset MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The finite decreasing power sum is bounded by one plus its power integral, retaining the cancellation at σ = 1. -/
theorem sum_rpow_neg_le_one_add_power_integral {σ x : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≠ 1) (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (n : ℝ)^(-σ) ≤ 1+(x^(1-σ)-1)/(1-σ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hi : 0 ≤ ∫ t in (1 : ℝ)..x, Int.fract t*t^(-σ-1) :=
    intervalIntegral.integral_nonneg hx fun t ht => mul_nonneg (Int.fract_nonneg _)
      (Real.rpow_nonneg (zero_le_one.trans ht.1) _)
  rw [sum_rpow_neg_abel_formula hσ1 hx]
  have hmain : x^(1-σ)/(1-σ)-σ/(1-σ) = 1+(x^(1-σ)-1)/(1-σ) := by
    field_simp [sub_ne_zero.mpr hσ1.symm]
    ring
  rw [← hmain]
  linarith only [mul_nonneg (Int.fract_nonneg x) (Real.rpow_nonneg hx0.le (-σ)), mul_nonneg hσ hi]

/-- A single logarithmic majorant for all real exponents, continuous across σ = 1. -/
theorem sum_rpow_neg_le_max_power_log {σ x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (n : ℝ)^(-σ) ≤ x^(max (1-σ) 0)*(1+Real.log x) := by
  let d := max (1-σ) 0
  have hd : 0 ≤ d := le_max_right ..
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, x^d*(n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hn0 := zero_lt_one.trans_le hn1
      have hnx : (n : ℝ) ≤ x := (Nat.floor_le hx0.le).trans' (by exact_mod_cast (mem_Icc.mp hn).2)
      have hpow := (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left (1-σ) 0)).trans
        (Real.rpow_le_rpow hn0.le hnx hd)
      calc
        _ = (n : ℝ)^(1-σ)*(n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]
          congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hn0.le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log hx) (Real.rpow_nonneg hx0.le _)

end AnalyticNumberTheory.AnalyticTools.Summation
