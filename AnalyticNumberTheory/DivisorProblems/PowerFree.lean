import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Integers free of nontrivial kth powers -/

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace AnalyticNumberTheory.DivisorProblems

/-- No kth power except that of one divides n. For positive k this excludes zero. -/
def IsPowerFree (k n : ℕ) : Prop := ∀ d : ℕ, d^k ∣ n → d = 1

/-- The largest base whose kth power divides n is one exactly when n is kth-power-free. -/
theorem isPowerFree_iff_floorRoot_eq_one {k n : ℕ} :
    IsPowerFree k n ↔ Nat.floorRoot k n = 1 := by
  refine ⟨fun h => h _ Nat.floorRoot_pow_dvd,fun h d hd => ?_⟩
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.pow_dvd_iff_dvd_floorRoot.mp hd : d ∣ 1)

/-- At exponent two this condition agrees with squarefreeness, including at zero. -/
theorem isPowerFree_two_iff {n : ℕ} : IsPowerFree 2 n ↔ Squarefree n := by
  simp only [IsPowerFree,Squarefree,pow_two,Nat.isUnit_iff]

/-- Increasing the exponent preserves the power-free condition. -/
theorem IsPowerFree.mono {j k n : ℕ} (h : IsPowerFree j n) (hjk : j ≤ k) :
    IsPowerFree k n :=
  fun d hd => h d ((pow_dvd_pow d hjk).trans hd)

/-- The indicator of the integers free of nontrivial kth powers. -/
def powerFreeIndicator (k n : ℕ) : ℕ := if Nat.floorRoot k n = 1 then 1 else 0

/-- The indicator is one precisely on kth-power-free integers. -/
theorem powerFreeIndicator_eq_one {k n : ℕ} :
    powerFreeIndicator k n = 1 ↔ IsPowerFree k n := by
  simp [powerFreeIndicator,isPowerFree_iff_floorRoot_eq_one]

/-- The exponent one indicator is supported only at one. -/
theorem powerFreeIndicator_one (n : ℕ) : powerFreeIndicator 1 n = if n = 1 then 1 else 0 := by
  simp [powerFreeIndicator]

/-- The squarefree indicator is the square of the Möbius function. -/
theorem powerFreeIndicator_two (n : ℕ) : (powerFreeIndicator 2 n : ℤ) = μ n ^ 2 := by
  by_cases h : Squarefree n
  · rw [powerFreeIndicator_eq_one.mpr (isPowerFree_two_iff.mpr h),
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree h, Nat.cast_one]
  · have h' := mt (fun h₁ : Nat.floorRoot 2 n = 1 =>
      isPowerFree_two_iff.mp (isPowerFree_iff_floorRoot_eq_one.mpr h₁)) h
    simp [powerFreeIndicator,h',ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

/-- The bases of the kth-power divisors form the divisor set of the
factorization root. This includes the empty divisor set at zero. -/
theorem divisors_filter_pow_dvd {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    n.divisors.filter (fun d => d ^ k ∣ n) = (Nat.floorRoot k n).divisors := by
  ext d
  rw [Finset.mem_filter,Nat.mem_divisors,Nat.mem_divisors,← Nat.pow_dvd_iff_dvd_floorRoot,
    Nat.floorRoot_ne_zero]
  exact ⟨fun h => ⟨h.2,hk,h.1.2⟩,fun h => ⟨⟨(dvd_pow_self _ hk).trans h.1,h.2.2⟩,h.1⟩⟩

/-- Summing Möbius over the divisors of the factorization root detects kth-power-freeness. -/
theorem sum_moebius_divisors_floorRoot (k n : ℕ) :
    ∑ d ∈ (Nat.floorRoot k n).divisors, μ d = (powerFreeIndicator k n : ℤ) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  simp [powerFreeIndicator]

/-- Möbius inversion over the bases of all kth-power divisors. -/
theorem sum_moebius_pow_dvd {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    ∑ d ∈ n.divisors with d ^ k ∣ n, μ d = (powerFreeIndicator k n : ℤ) := by
  rw [divisors_filter_pow_dvd hk,sum_moebius_divisors_floorRoot]

end AnalyticNumberTheory.DivisorProblems
