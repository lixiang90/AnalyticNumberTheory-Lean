import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Generalized von Mangoldt functions and Selberg's identity -/

noncomputable section
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- Pointwise multiplication by log is a derivation for Dirichlet convolution. -/
theorem log_weight_convolution (a b : ArithmeticFunction ℝ) :
    (a*b).pmul log = a.pmul log * b + a * b.pmul log := by
  ext n
  rw [pmul_apply,ArithmeticFunction.mul_apply,Finset.sum_mul,_root_.add_apply,
    ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have ha := left_ne_zero_of_mul (he.trans_ne hn)
  have hb := right_ne_zero_of_mul (he.trans_ne hn)
  rw [pmul_apply,pmul_apply,log_apply,log_apply,log_apply,← he,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

/-- The kth generalized von Mangoldt function is the Möbius convolution
of the pointwise kth power of the logarithm. -/
def generalizedMangoldt (k : ℕ) : ArithmeticFunction ℝ :=
  log.ppow k * μ

/-- The order zero function is the convolution unit. -/
theorem generalizedMangoldt_zero : generalizedMangoldt 0 = 1 := by
  rw [generalizedMangoldt,ppow_zero,coe_zeta_mul_coe_moebius]

/-- Order one recovers the usual von Mangoldt function. -/
theorem generalizedMangoldt_one : generalizedMangoldt 1 = Λ := by
  rw [generalizedMangoldt,ppow_one,log_mul_moebius_eq_vonMangoldt]

/-- Summing over divisors recovers the pointwise logarithm power as an arithmetic function. -/
theorem generalizedMangoldt_mul_zeta (k : ℕ) : generalizedMangoldt k * ζ = log.ppow k := by
  rw [generalizedMangoldt,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

/-- The divisor sum of the kth generalized von Mangoldt function is log(n)^k
for n positive. This includes order zero. -/
theorem sum_generalizedMangoldt_divisors (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, generalizedMangoldt k d = Real.log n ^ k := by
  rw [← coe_mul_zeta_apply,generalizedMangoldt_mul_zeta]
  rcases k with _|k
  · simp [zeta_apply_ne hn]
  · rw [ppow_apply (Nat.succ_pos k),log_apply]

/-- The logarithmic product rule gives the recursion at every order. -/
theorem generalizedMangoldt_succ (k : ℕ) :
    generalizedMangoldt (k+1) =
      (generalizedMangoldt k).pmul log + generalizedMangoldt k * Λ := by
  calc
    _ = (generalizedMangoldt k * ζ).pmul log * μ := by
      rw [generalizedMangoldt_mul_zeta,← ppow_succ]
      rfl
    _ = _ := by
      rw [log_weight_convolution,add_mul,mul_assoc,coe_zeta_mul_coe_moebius,
        mul_one,zeta_pmul,mul_assoc,log_mul_moebius_eq_vonMangoldt]

/-- All generalized von Mangoldt functions take nonnegative values. -/
theorem generalizedMangoldt_nonneg (k n : ℕ) : 0 ≤ generalizedMangoldt k n := by
  induction k generalizing n with
  | zero => rw [generalizedMangoldt_zero,ArithmeticFunction.one_apply]; split <;> simp
  | succ k ih =>
    rw [generalizedMangoldt_succ,_root_.add_apply,pmul_apply,log_apply,ArithmeticFunction.mul_apply]
    exact add_nonneg (mul_nonneg (ih n) (Real.log_natCast_nonneg n))
      (Finset.sum_nonneg fun d _ => mul_nonneg (ih d.1) vonMangoldt_nonneg)

/-- Each individual coefficient is bounded by the full sum over divisors. -/
theorem generalizedMangoldt_le_log_pow (k n : ℕ) :
    generalizedMangoldt k n ≤ Real.log n ^ k := by
  by_cases hn : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero]
    exact pow_nonneg (Real.log_natCast_nonneg _) _
  rw [← sum_generalizedMangoldt_divisors k hn]
  exact Finset.single_le_sum (f := fun d => generalizedMangoldt k d)
    (fun d _ => generalizedMangoldt_nonneg _ _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hn⟩)

/-- Selberg's identity as an equality in the Dirichlet convolution algebra.
The square on the right is pointwise. -/
theorem selberg_identity :
    vonMangoldt.pmul log + Λ * Λ = (μ : ArithmeticFunction ℝ) * log.ppow 2 := by
  rw [mul_comm (μ : ArithmeticFunction ℝ),← generalizedMangoldt]
  exact (by simpa [generalizedMangoldt_one] using (generalizedMangoldt_succ 1).symm)

/-- Divisor-sum form of Selberg's identity at an individual integer. -/
theorem selberg_identity_apply (n : ℕ) :
    Λ n * Real.log n + (∑ d ∈ n.divisors, Λ d * Λ (n/d)) =
      ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n/d : ℕ) : ℝ) ^ 2 := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a n) selberg_identity
  simp only [_root_.add_apply,pmul_apply,log_apply,ArithmeticFunction.mul_apply,ppow_apply (by decide : 0 < 2),
    intCoe_apply] at h
  rwa [Nat.sum_divisorsAntidiagonal (fun x y => Λ x * Λ y),
    Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℝ) * Real.log y ^ 2)] at h

end AnalyticNumberTheory.PrimeDistribution
