import AnalyticNumberTheory.DirichletSeries.LinearMean

/-! # Unit differences of the first Riesz mean of a sequence -/

noncomputable section

open Complex Finset
namespace AnalyticNumberTheory.DirichletSeries

/-- The normalized first Riesz mean, with weight 1−n/x at positive integers n≤x. -/
def linearRieszMean (a : ℕ → ℂ) (x : ℝ) : ℂ := linearWeightedSum a x / (x : ℂ)

/-- The normalized mean as a finite sum at a positive real cutoff. -/
theorem linearRieszMean_eq_sum (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) :
    linearRieszMean a x = ∑ n ∈ Icc 1 ⌊x⌋₊, a n * (1 - n / (x : ℂ)) := by
  rw [linearRieszMean, linearWeightedSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne']

private theorem insert_next (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
  ext n
  simp only [mem_Icc, mem_insert]
  omega

/-- The first additive difference equals the partial sum plus the
fractional part of x times the next coefficient, including integer x. -/
theorem linearWeightedSum_add_one_sub (a : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    linearWeightedSum a (x + 1) - linearWeightedSum a x =
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n) + a (⌊x⌋₊ + 1) * ((x : ℂ) - ⌊x⌋₊) := by
  simp only [linearWeightedSum, Nat.floor_add_one hx, insert_next, Complex.ofReal_add,
    Complex.ofReal_one, sum_insert (show ⌊x⌋₊ + 1 ∉ Icc 1 ⌊x⌋₊ by simp), Nat.cast_add_one]
  rw [add_sub_assoc, ← sum_sub_distrib]
  have hp (n : ℕ) : a n * ((x : ℂ) + 1 - n) - a n * ((x : ℂ) - n) = a n := by ring
  simp_rw [hp]
  ring

/-- On integer cutoffs the unit difference recovers the inclusive coefficient sum. -/
theorem linearWeightedSum_nat_succ_sub (a : ℕ → ℂ) (m : ℕ) :
    linearWeightedSum a (m + 1 : ℝ) - linearWeightedSum a m = ∑ n ∈ Icc 1 m, a n := by
  simpa using linearWeightedSum_add_one_sub a (Nat.cast_nonneg (α := ℝ) m)

/-- The second additive difference recovers one individual coefficient
with no smoothness, convergence, or positivity hypotheses. -/
theorem linearWeightedSum_second_difference (a : ℕ → ℂ) (m : ℕ) :
    linearWeightedSum a (m + 2 : ℝ) - 2 * linearWeightedSum a (m + 1 : ℝ) +
      linearWeightedSum a m = a (m + 1) := by
  have h := linearWeightedSum_nat_succ_sub a (m + 1)
  rw [insert_next, sum_insert (by simp)] at h
  push_cast at h
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring] at h
  linear_combination h - linearWeightedSum_nat_succ_sub a m

end AnalyticNumberTheory.DirichletSeries
