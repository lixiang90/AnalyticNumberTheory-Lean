import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Linarith

/-! # Exact Bernoulli numbers for finite Euler–Maclaurin estimates

The binomial recurrence determines each even number from lower orders.
Odd orders above one vanish.
-/

namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem bernoulli_odd_step (k : ℕ) : bernoulli (2*k+3) = 0 :=
  bernoulli_eq_zero_of_odd ⟨k+1,by omega⟩ (by omega)

@[local simp] private theorem b3 : bernoulli 3 = 0 := bernoulli_odd_step 0

/-- The Bernoulli number B4 in the convention B₁ = −1/2. -/
@[local simp] theorem bernoulli_eq_4 : bernoulli 4 = -1/30 := by
  have h := sum_bernoulli 5
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

@[local simp] private theorem b5 : bernoulli 5 = 0 := bernoulli_odd_step 1

/-- The Bernoulli number B6 in the convention B₁ = −1/2. -/
@[local simp] theorem bernoulli_eq_6 : bernoulli 6 = 1/42 := by
  have h := sum_bernoulli 7
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

@[local simp] private theorem b7 : bernoulli 7 = 0 := bernoulli_odd_step 2

/-- The Bernoulli number B8 in the convention B₁ = −1/2. -/
@[local simp] theorem bernoulli_eq_8 : bernoulli 8 = -1/30 := by
  have h := sum_bernoulli 9
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

@[local simp] private theorem b9 : bernoulli 9 = 0 := bernoulli_odd_step 3

/-- The Bernoulli number B10 in the convention B₁ = −1/2. -/
@[local simp] theorem bernoulli_eq_10 : bernoulli 10 = 5/66 := by
  have h := sum_bernoulli 11
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

@[local simp] private theorem b11 : bernoulli 11 = 0 := bernoulli_odd_step 4

/-- The Bernoulli number B12 in the convention B₁ = −1/2. -/
@[local simp] theorem bernoulli_eq_12 : bernoulli 12 = -691/2730 := by
  have h := sum_bernoulli 13
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

@[local simp] private theorem b13 : bernoulli 13 = 0 := bernoulli_odd_step 5

/-- The Bernoulli number B14 in the convention B₁ = −1/2. -/
@[local simp] theorem bernoulli_eq_14 : bernoulli 14 = 7/6 := by
  have h := sum_bernoulli 15
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

@[local simp] private theorem b15 : bernoulli 15 = 0 := bernoulli_odd_step 6

/-- The Bernoulli number B16 in the convention B₁ = −1/2. -/
theorem bernoulli_eq_16 : bernoulli 16 = -3617/510 := by
  have h := sum_bernoulli 17
  rw [Finset.sum_range_succ] at h
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h
  linarith

end AnalyticNumberTheory.AnalyticTools.Summation
