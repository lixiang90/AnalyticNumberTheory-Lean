module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # A midpoint logarithmic bound for the harmonic sum

The integral of 1/t over each unit interval centered at a positive integer
strictly exceeds its midpoint value. The endpoint logarithms telescope.
-/

public section

open Finset

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A harmonic summand is strictly smaller than the difference of the two surrounding logarithms. -/
theorem inv_succ_lt_log_odd_sub (k : ℕ) :
    ((k : ℝ)+1)⁻¹ < Real.log (2*(k : ℝ)+3) - Real.log (2*(k : ℝ)+1) := by
  have ha : 0 < 2*(k : ℝ)+1 := by positivity
  have hb : 0 < 2*(k : ℝ)+3 := by positivity
  calc
    _ = 2*(2/(2*(k : ℝ)+1))/(2/(2*(k : ℝ)+1)+2) := by
      field_simp
      ring
    _ < Real.log (1+2/(2*(k : ℝ)+1)) := Real.lt_log_one_add_of_pos (by positivity)
    _ = _ := by
      rw [← Real.log_div hb.ne' ha.ne']
      congr 1
      field_simp
      ring

/-- The harmonic sum up to a positive integer m is strictly less than log(2m+1). -/
theorem sum_Icc_inv_lt_log_two_mul_add_one {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Icc 1 m, (k : ℝ)⁻¹ < Real.log (2*(m : ℝ)+1) := by
  have h (j : ℕ) : (∑ k ∈ Icc 1 j, (k : ℝ)⁻¹) ≤ Real.log (2*(j : ℝ)+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos j), Nat.cast_succ]
      have H := inv_succ_lt_log_odd_sub j
      rw [show 2*((j : ℝ)+1)+1=2*j+3 by ring]
      linarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [sum_Icc_succ_top (Nat.succ_pos j), Nat.cast_succ, show 2*((j : ℝ)+1)+1=2*j+3 by ring]
  linarith [h j, inv_succ_lt_log_odd_sub j]

end AnalyticNumberTheory.AnalyticTools.Summation
