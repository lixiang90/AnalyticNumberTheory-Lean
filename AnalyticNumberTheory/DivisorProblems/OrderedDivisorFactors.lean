import AnalyticNumberTheory.DivisorProblems.OrderedFactorizations
import Mathlib.Data.Nat.Choose.Basic

/-! # Prime factors of the generalized divisor function -/

open Finset ArithmeticFunction
namespace AnalyticNumberTheory.DivisorProblems

/-- The generalized divisor count is multiplicative at every order. -/
theorem isMultiplicative_orderedDivisorCount (k : ℕ) :
    (orderedDivisorCount k).IsMultiplicative :=
  isMultiplicative_zeta.pow

private theorem sum_multichoose_range (k m : ℕ) :
    ∑ j ∈ range (m+1), k.multichoose j = (k+1).multichoose m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.multichoose_succ_succ,add_comm]

/-- Each exponent m of a prime is distributed among k ordered factors.
The multichoose formula also handles order zero. -/
theorem orderedDivisorCount_prime_pow {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    orderedDivisorCount k (p ^ m) = k.multichoose m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [orderedDivisorCount]
    | succ m => simp [orderedDivisorCount,hp.ne_one]
  | succ k ih =>
    rw [orderedDivisorCount_succ,Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    exact sum_multichoose_range k m

/-- At positive order k+1 the coefficient is the binomial coefficient
choosing k separators from m+k positions. -/
theorem orderedDivisorCount_succ_prime_pow {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    orderedDivisorCount (k+1) (p ^ m) = (m+k).choose k := by
  rw [orderedDivisorCount_prime_pow hp,Nat.multichoose_eq,
    show k+1+m-1=m+k by omega,Nat.choose_symm_add]

/-- Product formula for the ordered divisor count using the prime exponents of n. -/
theorem orderedDivisorCount_eq_prod_choose (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    orderedDivisorCount k n =
      ∏ p ∈ n.primeFactors, (k+n.factorization p-1).choose (n.factorization p) := by
  rw [(isMultiplicative_orderedDivisorCount k).multiplicative_factorization _ hn]
  refine prod_congr n.support_factorization fun p hp => ?_
  exact (orderedDivisorCount_prime_pow (Nat.prime_of_mem_primeFactors hp) k _).trans
    (Nat.multichoose_eq _ _)

/-- Each exponent e offers e+1 choices for the exponent in a divisor. -/
theorem card_divisors_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  rw [← orderedDivisorCount_two,orderedDivisorCount_eq_prod_choose 2 hn]
  exact prod_congr rfl fun p _ => (Nat.multichoose_eq 2 _).symm.trans (Nat.multichoose_two _)

end AnalyticNumberTheory.DivisorProblems
