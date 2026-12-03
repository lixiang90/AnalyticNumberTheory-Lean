import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! # An exponential bound for the factorial ratio starting at two -/

open Real
namespace AnalyticNumberTheory.AnalyticTools

/-- The ratio n^n/n! grows by at most e when n is increased by one. -/
theorem pow_self_div_factorial_succ_le {n : ℕ} (hn : 0 < n) :
    ((n+1 : ℕ) : ℝ)^(n+1)/((n+1).factorial : ℝ) ≤ Real.exp 1 * ((n : ℝ)^n/(n.factorial : ℝ)) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have he : (n : ℝ)+1 ≤ Real.exp ((n : ℝ)⁻¹)*(n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((n : ℝ)⁻¹)) hn₀.le
    simpa [add_mul,hn₀.ne',add_comm] using h
  have hpow := pow_le_pow_left₀ (by positivity) he n
  rw [mul_pow, ← Real.exp_nat_mul, mul_inv_cancel₀ hn₀.ne'] at hpow
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ]
  calc
    _ = ((n : ℝ)+1)^n/(n.factorial : ℝ) := by field_simp
    _ ≤ (Real.exp 1*(n : ℝ)^n)/(n.factorial : ℝ) := div_le_div_of_nonneg_right hpow hf.le
    _ = _ := by ring

/-- Anchoring at 2! gives n^n/n! ≤ 2 exp(n−2) for n≥2. The prefactor
2/e² survives when this bound is summed over the even sieve layers. -/
theorem pow_self_div_factorial_le_two_exp {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)^n/(n.factorial : ℝ) ≤ 2*Real.exp ((n : ℝ)-2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial_succ]
  | succ n hn ih =>
    apply (pow_self_div_factorial_succ_le (by omega : 0 < n)).trans
    apply (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq
    rw [show Real.exp 1*(2*Real.exp ((n : ℝ)-2)) = 2*(Real.exp 1*Real.exp ((n : ℝ)-2)) by ring,
      ← Real.exp_add, Nat.cast_add_one]
    congr 2
    ring

end AnalyticNumberTheory.AnalyticTools
