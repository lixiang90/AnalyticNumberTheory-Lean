import AnalyticNumberTheory.DirichletSeries.LogPerronOrdinary

/-! # Recovering sharp arithmetic sums by logarithmic differences -/

noncomputable section
open Real Finset
namespace AnalyticNumberTheory.DirichletSeries

/-- Between cutoffs having the same integer part, a logarithmically weighted
sum is affine as a function of the logarithm of the cutoff. -/
theorem logWeightedSum_sub_of_floor_eq (a : ℕ → ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hfloor : ⌊y⌋₊ = ⌊x⌋₊) :
    logWeightedSum a y - logWeightedSum a x =
      (log (y/x) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n := by
  rw [logWeightedSum, logWeightedSum, hfloor, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  rw [Real.log_div hy.ne' hp.ne', Real.log_div hx.ne' hp.ne', Real.log_div hy.ne' hx.ne']
  push_cast
  ring

/-- A half-step above a positive integer introduces no new summand, so the
logarithmic difference recovers the inclusive sharp partial sum exactly. -/
theorem logWeightedSum_half_step (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, a n) =
      (logWeightedSum a (N+1/2) - logWeightedSum a N)/(log (1+1/(2*(N : ℝ))) : ℂ) := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hy : 0 < (N : ℝ)+1/2 := by positivity
  have hfloor : ⌊(N : ℝ)+1/2⌋₊ = ⌊(N : ℝ)⌋₊ := by
    rw [Nat.floor_natCast, Nat.floor_eq_iff hy.le]
    constructor <;> linarith
  rw [logWeightedSum_sub_of_floor_eq a hp hy hfloor, Nat.floor_natCast,
    show ((N : ℝ)+1/2)/N = 1+1/(2*(N : ℝ)) by field_simp]
  have hl : 0 < log (1+1/(2*(N : ℝ))) := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')).symm

/-- The reciprocal logarithmic spacing for the half-step is at most 2N+1. -/
theorem inv_log_half_step_le {N : ℕ} (hN : 1 ≤ N) :
    (log (1+1/(2*(N : ℝ))))⁻¹ ≤ 2*(N : ℝ)+1 := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let r := 1+1/(2*(N : ℝ))
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr₀ := zero_lt_one.trans hr
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hr₀)
  rw [Real.log_inv] at hl
  have he : 1-r⁻¹ = (2*(N : ℝ)+1)⁻¹ := by dsimp only [r]; field_simp; ring
  have hlow : (2*(N : ℝ)+1)⁻¹ ≤ log r := by rw [← he]; linarith only [hl]
  exact (inv_anti₀ (inv_pos.mpr (by positivity)) hlow).trans_eq (inv_inv _)

end AnalyticNumberTheory.DirichletSeries
