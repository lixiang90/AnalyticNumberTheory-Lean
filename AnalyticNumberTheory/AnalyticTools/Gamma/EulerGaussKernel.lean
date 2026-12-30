import AnalyticNumberTheory.AnalyticTools.Gamma.Basic

/-! # An explicit approximation to the exponential kernel in Euler's limit formula -/

noncomputable section
open Set MeasureTheory Complex
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The polynomial kernel on the interval of integration, extended by zero. -/
def eulerGaussKernel (n : ℕ) (x : ℝ) : ℝ :=
  (Ioc (0:ℝ) n).indicator (fun t => (1-t/n)^n) x

/-- The polynomial kernel approximates the exponential from below with a
quadratic error. This estimate also holds on the negative half of the interval. -/
theorem exp_sub_one_sub_div_pow_bounds {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : |x| ≤ n) :
    0 ≤ Real.exp (-x) - (1-x/n)^n ∧
      Real.exp (-x) - (1-x/n)^n ≤ x^2 / n * Real.exp (-x) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : x ≤ n := (le_abs_self _).trans hx
  have h₂ : -x ≤ n := (neg_le_abs _).trans hx
  refine ⟨sub_nonneg.mpr (Real.one_sub_div_pow_le_exp_neg h₁), ?_⟩
  have hp : (1+x/n)^n ≤ Real.exp x := by
    simpa only [neg_div, sub_neg_eq_add, neg_neg] using Real.one_sub_div_pow_le_exp_neg h₂
  have hsq : (x/n)^2 ≤ 1 := by
    have h : |x / (n:ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn']
      exact div_le_one_of_le₀ hx hn'.le
    nlinarith [sq_abs (x/(n:ℝ)), abs_nonneg (x/(n:ℝ))]
  have hlow : 1 - x^2 / n ≤ (1-x/n)^n * Real.exp x := by
    calc
      _ = 1 + (n:ℝ) * (-(x/n)^2) := by field_simp; ring
      _ ≤ (1 + (-(x/n)^2))^n := one_add_mul_le_pow (by linarith) _
      _ = (1-x/n)^n * (1+x/n)^n := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp
        (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h₁ hn'.le)) _)
  have he := mul_le_mul_of_nonneg_right hlow (Real.exp_pos (-x)).le
  rw [mul_assoc _ (Real.exp x), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at he
  linarith

/-- The same error bound holds on the entire positive ray after extension
by zero. For x greater than n the quadratic multiplier is at least one. -/
theorem eulerGaussKernel_error {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    0 ≤ Real.exp (-x) - eulerGaussKernel n x ∧
      Real.exp (-x) - eulerGaussKernel n x ≤ x^2 / n * Real.exp (-x) := by
  unfold eulerGaussKernel
  rcases le_or_gt x (n : ℝ) with h|h
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx,h⟩)]
    exact exp_sub_one_sub_div_pow_bounds hn (by rwa [abs_of_pos hx])
  · rw [indicator_of_notMem (notMem_Ioc_of_gt h), sub_zero]
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hle : 1 ≤ x^2/n := (one_le_div (by positivity : (0:ℝ)<n)).mpr (by nlinarith)
    exact ⟨(Real.exp_pos _).le, le_mul_of_one_le_left (Real.exp_pos _).le hle⟩

private theorem kernel_mul_cpow_eq_indicator (n : ℕ) (s : ℂ) :
    (fun x : ℝ => (eulerGaussKernel n x : ℂ) * (x:ℂ)^(s-1)) =
      (Ioc (0:ℝ) n).indicator (fun x : ℝ => ((1 - x/n)^n : ℝ) * (x:ℂ)^(s-1)) := by
  funext x
  by_cases h : x ∈ Ioc (0:ℝ) n <;> simp [eulerGaussKernel, h]

/-- Euler's approximating integral written over a fixed domain. -/
theorem GammaSeq_eq_integral_kernel {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    GammaSeq s n = ∫ x in Ioi (0:ℝ), (eulerGaussKernel n x : ℂ) * (x:ℂ)^(s-1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn.ne', intervalIntegral.integral_of_le
    (Nat.cast_nonneg n)]
  rw [kernel_mul_cpow_eq_indicator, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

/-- Absolute integrability of the finite polynomial approximation on the positive ray. -/
theorem integrableOn_eulerGaussKernel_cpow {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (eulerGaussKernel n x : ℂ) * (x:ℂ)^(s-1)) (Ioi 0) := by
  rw [kernel_mul_cpow_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
  apply IntervalIntegrable.continuousOn_mul
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    rwa [sub_re, one_re, ← zero_sub, sub_lt_sub_iff_right]
  · fun_prop

end AnalyticNumberTheory.AnalyticTools.Gamma
