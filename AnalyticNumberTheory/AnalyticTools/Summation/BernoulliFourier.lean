import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliKernels

/-! # Fourier series and signs of normalized periodic Bernoulli functions -/

noncomputable section
open Real Set
open scoped Nat
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem phase_fract (n : ℕ) (x : ℝ) :
    2 * π * n * Int.fract x = 2 * π * n * x - ↑((n : ℤ) * ⌊x⌋) * (2 * π) := by
  rw [Int.fract, Int.cast_mul, Int.cast_natCast]
  ring

/-- The cosine series of the even kernel at every real point, including integers.
The term at zero vanishes by the convention for division by zero in Lean. -/
theorem hasSum_bernoulliKernel_cos {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasSum (fun n : ℕ => 1 / (n : ℝ)^(2*m) * Real.cos (2*π*n*x))
      ((2*π)^(2*m) / 2 * ((-1:ℝ)^(m+1) * bernoulliKernel (2*m) x)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := m) (by omega)
    (show Int.fract x ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  simp_rw [phase_fract, Real.cos_sub_int_mul_two_pi] at h
  convert h using 1
  unfold bernoulliKernel periodicBernoulli bernoulliFun
  ring

/-- The sine series of the odd kernel of order at least three. The sawtooth,
whose values at the jumps differ from the Fourier midpoint, is excluded. -/
theorem hasSum_bernoulliKernel_sin {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasSum (fun n : ℕ => 1 / (n : ℝ)^(2*m+1) * Real.sin (2*π*n*x))
      ((2*π)^(2*m+1) / 2 * ((-1:ℝ)^(m+1) * bernoulliKernel (2*m+1) x)) := by
  have h := hasSum_one_div_nat_pow_mul_sin (k := m) (by omega)
    (show Int.fract x ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  simp_rw [phase_fract, Real.sin_sub_int_mul_two_pi] at h
  convert h using 1
  unfold bernoulliKernel periodicBernoulli bernoulliFun
  ring

/-- The even-order normalized periodic Bernoulli functions are even. -/
theorem bernoulliKernel_even_neg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    bernoulliKernel (2*m) (-x) = bernoulliKernel (2*m) x := by
  have h := hasSum_bernoulliKernel_cos hm (-x)
  simp only [mul_neg, cos_neg] at h
  exact mul_left_cancel₀ (by positivity : (-1:ℝ)^(m+1) ≠ 0)
    (mul_left_cancel₀ (by positivity : (2*π)^(2*m)/2 ≠ 0)
      (h.unique (hasSum_bernoulliKernel_cos hm x)))

/-- The odd-order normalized periodic Bernoulli functions above degree one are odd. -/
theorem bernoulliKernel_odd_neg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    bernoulliKernel (2*m+1) (-x) = -bernoulliKernel (2*m+1) x := by
  have h := hasSum_bernoulliKernel_sin hm (-x)
  simp only [mul_neg, sin_neg] at h
  apply mul_left_cancel₀ (by positivity : (-1:ℝ)^(m+1) ≠ 0)
  apply mul_left_cancel₀ (by positivity : (2*π)^(2*m+1)/2 ≠ 0)
  rw [mul_neg, mul_neg]
  exact h.unique (hasSum_bernoulliKernel_sin hm x).neg

/-- The signs of the even Bernoulli values at zero alternate, starting with
the positive value in degree two. -/
theorem bernoulliKernel_even_sign {m : ℕ} (hm : 1 ≤ m) :
    0 < (-1:ℝ)^(m+1) * bernoulliKernel (2*m) 0 := by
  have h := hasSum_bernoulliKernel_cos hm 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  have hp := h.summable.tsum_pos (fun n => by positivity) 1 (by simp)
  rw [h.tsum_eq] at hp
  exact pos_of_mul_pos_right hp (by positivity)

/-- The even kernel, with its alternating sign removed, is maximal at zero. -/
theorem bernoulliKernel_even_sub_nonneg {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    0 ≤ (-1:ℝ)^(m+1) * (bernoulliKernel (2*m) 0 - bernoulliKernel (2*m) x) := by
  rw [mul_sub, sub_nonneg]
  refine (le_abs_self _).trans ?_
  conv_rhs => rw [← abs_of_pos (bernoulliKernel_even_sign hm)]
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_bernoulliKernel_even_le hm x) (abs_nonneg _)

end AnalyticNumberTheory.AnalyticTools.Summation
