import AnalyticNumberTheory.AnalyticTools.Gamma.Basic

/-! # Finite Euler products and the Euler–Gauss limit for reciprocal Gamma -/

noncomputable section
open Complex Filter Finset
open scoped Topology Nat
namespace AnalyticNumberTheory.AnalyticTools.Gamma

private theorem euler_step_cpow (n : ℕ) (s : ℂ) :
    (1 + 1 / ((n:ℂ)+1)) ^ (-s) = ((n:ℂ)+1)^s / ((n:ℂ)+1+1)^s := by
  have he := div_cpow_ofReal_nonneg
    (show 0 ≤ (n:ℝ)+1+1 by positivity) (show 0 ≤ (n:ℝ)+1 by positivity) s
  push_cast at he
  rw [show 1 + 1 / ((n:ℂ)+1) = ((n:ℂ)+1+1) / ((n:ℂ)+1) by
    field_simp [Nat.cast_add_one_ne_zero n], cpow_neg, he, inv_div]

/-- The finite Euler product is a rising factorial divided by n! and
the power of n+1. The identity is valid also at zeros of reciprocal Gamma. -/
theorem mul_prod_range_eulerFactor (s : ℂ) (n : ℕ) :
    s * (∏ j ∈ range n, eulerFactor s j) =
      (∏ j ∈ range (n+1), (s+j)) / ((n ! : ℂ) * ((n:ℂ)+1)^s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih, prod_range_succ _ (n+1), eulerFactor, euler_step_cpow,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h : (n:ℂ)+1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h' : ((n:ℂ)+1)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h)
    have h₂ : ((n:ℂ)+1+1)^s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by
      exact_mod_cast Nat.succ_ne_zero (n+1)))
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    ring

/-- Euler–Gauss limit for reciprocal Gamma, with no pole exclusion.
At every nonpositive integer the numerator vanishes from some index onward. -/
theorem tendsto_eulerGauss_reciprocal (s : ℂ) :
    Tendsto (fun n : ℕ => (∏ j ∈ range (n+1), (s+j)) / ((n ! : ℂ) * ((n:ℂ)+1)^s))
      atTop (𝓝 (Complex.Gamma s)⁻¹) := by
  rw [inv_gamma_eq_euler_tprod]
  exact ((multipliable_eulerFactor s).hasProd.tendsto_prod_nat.const_mul s).congr
    (mul_prod_range_eulerFactor s)

/-- The reciprocal functional equation holds on the entire plane, including zero. -/
theorem inv_gamma_recurrence (s : ℂ) :
    (Complex.Gamma s)⁻¹ = s * (Complex.Gamma (s+1))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs]
  rw [gamma_add_one hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

end AnalyticNumberTheory.AnalyticTools.Gamma
