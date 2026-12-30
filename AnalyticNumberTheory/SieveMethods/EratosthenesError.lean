import AnalyticNumberTheory.SieveMethods.CombinatorialSieve

/-! # Exact main term and remainder of the Eratosthenes sieve -/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace AnalyticNumberTheory.SieveMethods

/-- Signed remainder obtained by keeping every divisor in inclusion-exclusion. -/
def SieveData.legendreError (s : SieveData) (z : ℝ) : ℝ :=
  ∑ d∈(s.prodPrimes z).divisors, (μ d:ℝ)*s.rem d

/-- Exact decomposition of a finite sieve into its Euler-product main term
and the signed sum of its congruence errors. -/
theorem SieveData.siftedCount_eq_main_add_error (s : SieveData) (z : ℝ) :
    (siftedCount s.A s.prodPrimes z : ℝ) = s.X*s.eulerProd z + s.legendreError z := by
  rw [legendre_siftedCount _ _ (s.prodPrimes_ne_zero z),s.eulerProd_eq_sum_divisors,
    SieveData.legendreError,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [s.card_sieveMultiple_eq]
  ring

/-- When the error at each divisor is at most the multiplicative number
of excluded residue classes, the total error is bounded by the product
of one plus the local root counts. -/
theorem SieveData.abs_legendreError_le_prod (s : SieveData) (z : ℝ)
    (hr : ∀ d∈(s.prodPrimes z).divisors, |s.rem d| ≤ s.omega d) :
    |s.legendreError z| ≤ ∏ p∈(s.prodPrimes z).primeFactors,(1+s.omega p) := by
  rw [s.omega_mult.prodPrimeFactors_one_add_of_squarefree (s.prodPrimes_squarefree z)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun d hd => ?_
  rw [abs_mul]
  apply le_trans _ (hr d hd)
  exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))

/-- Eratosthenes' sieve with at most A excluded classes at each of r
sieving primes has absolute error at most (1+A)^r. -/
theorem eratosthenes_sieve_bound (s : SieveData) (z A : ℝ)
    (hA : ∀ p∈(s.prodPrimes z).primeFactors, s.omega p ≤ A)
    (hr : ∀ d∈(s.prodPrimes z).divisors, |s.rem d| ≤ s.omega d) :
    |(siftedCount s.A s.prodPrimes z:ℝ)-s.X*s.eulerProd z| ≤
      (1+A)^(s.prodPrimes z).primeFactors.card := by
  rw [s.siftedCount_eq_main_add_error,add_sub_cancel_left,← Finset.prod_const]
  apply (s.abs_legendreError_le_prod z hr).trans
  exact Finset.prod_le_prod₀ (fun p hp =>
    add_nonneg zero_le_one (s.omega_nonneg_of_prime p (Nat.prime_of_mem_primeFactors hp)))
    (fun p hp => add_le_add le_rfl (hA p hp))

end AnalyticNumberTheory.SieveMethods
