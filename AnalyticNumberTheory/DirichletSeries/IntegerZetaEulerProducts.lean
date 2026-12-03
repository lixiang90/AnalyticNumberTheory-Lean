module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Euler products for the real values of zeta at positive integer arguments -/

public section

namespace AnalyticNumberTheory.DirichletSeries

/-- The Euler product of the reciprocal power function has the same value as
its convergent Dirichlet series. -/
theorem hasProd_inv_prime_powers (k : ℕ) (hk : 0<k) {Z : ℝ}
    (h : HasSum (fun n : ℕ => 1/(n:ℝ)^k) Z) :
    HasProd (fun p : Nat.Primes => (1-1/(p.val:ℝ)^k)⁻¹) Z := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => 1/(n:ℝ)^k
    map_one' := by simp
    map_zero' := by simp [Nat.ne_of_gt hk]
    map_mul' := by intro m n; simp [mul_pow,one_div,mul_comm] }
  have hf (n : ℕ) : ‖f n‖=1/(n:ℝ)^k := Real.norm_of_nonneg (by change 0≤1/(n:ℝ)^k; positivity)
  have hs : Summable (fun n => ‖f n‖) := by simpa only [hf] using h.summable
  have H := EulerProduct.eulerProduct_completely_multiplicative_hasProd hs
  change HasProd (fun p : Nat.Primes => (1-1/(p.val:ℝ)^k)⁻¹) (∑' n : ℕ,1/(n:ℝ)^k) at H
  simpa only [h.tsum_eq] using H

/-- The real reciprocal-power series sums to the real part of ζ(k) for k > 1. -/
theorem hasSum_real_zeta_nat {k : ℕ} (hk : 1 < k) :
    HasSum (fun n : ℕ => 1 / (n : ℝ)^k) (riemannZeta k).re := by
  have he : ((∑' n : ℕ, 1 / (n : ℝ)^k : ℝ) : ℂ) = riemannZeta k := by
    rw [Complex.ofReal_tsum, zeta_nat_eq_tsum_of_gt_one hk]
    apply tsum_congr
    intro n
    push_cast
    rfl
  rw [← he, Complex.ofReal_re]
  exact (Real.summable_one_div_nat_pow.mpr hk).hasSum

/-- Each real zeta value at an integer k > 1 contains the positive unit term. -/
theorem one_le_real_zeta_nat {k : ℕ} (hk : 1 < k) : 1 ≤ (riemannZeta k).re := by
  have H := hasSum_real_zeta_nat hk
  have h := H.summable.sum_le_tsum {1} (fun n _ => by positivity)
  rw [← H.tsum_eq]
  simpa using h

/-- The traditional real Euler product for ζ(k), k > 1. -/
theorem hasProd_real_zeta_nat {k : ℕ} (hk : 1 < k) :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p.val : ℝ)^k)⁻¹) (riemannZeta k).re :=
  hasProd_inv_prime_powers k (by omega) (hasSum_real_zeta_nat hk)

end AnalyticNumberTheory.DirichletSeries
