import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Arithmetic errors at a cutoff on the number of prime divisors -/

noncomputable section
open Finset Real
namespace AnalyticNumberTheory.SieveMethods

/-- The weight of all subsets with at most k elements is bounded by
the k-th power of one plus the total singleton weight. -/
theorem sum_powerset_prod_card_le {α : Type*} (S : Finset α) (g : α → ℝ)
    (hg : ∀ p∈S, 0 ≤ g p) (k : ℕ) :
    (∑ T∈S.powerset, if T.card ≤ k then ∏ p∈T, g p else 0) ≤ (1+∑ p∈S,g p)^k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a S ha ih =>
    have ha₀ := hg a (mem_insert_self ..)
    have hgS (p : α) (hp : p∈S) := hg p (mem_insert_of_mem hp)
    have hS : 0 ≤ 1+∑ p∈S,g p := add_nonneg zero_le_one (sum_nonneg hgS)
    rw [Finset.sum_powerset_insert ha,Finset.sum_insert ha]
    cases k with
    | zero =>
      have hzero (T : Finset α) : ¬ (insert a T).card ≤ 0 := by simp
      simp only [hzero, ite_false, sum_const_zero, add_zero, pow_zero]
      simpa only [pow_zero] using ih hgS 0
    | succ k =>
      have hsplit (T : Finset α) (hT : T ∈ S.powerset) :
          (if (insert a T).card ≤ k+1 then ∏ p∈insert a T, g p else 0) =
            g a * (if T.card ≤ k then ∏ p∈T, g p else 0) := by
        have hnot := notMem_mono (mem_powerset.mp hT) ha
        simp only [Finset.card_insert_of_notMem hnot,Finset.prod_insert hnot,Nat.succ_le_succ_iff]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hsplit,← Finset.mul_sum]
      apply (add_le_add (ih hgS (k+1)) (mul_le_mul_of_nonneg_left (ih hgS k) ha₀)).trans
      calc
        _ = (1+(g a+∑ p∈S,g p))*(1+∑ p∈S,g p)^k := by ring
        _ ≤ _ := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (by linarith) k) (by linarith)

/-- For the pure Brun sieve, a bound by the multiplicative root count
at each squarefree modulus gives an explicit total error through order k. -/
theorem sum_abs_pure_brun_rem_le (s : SieveData) (z : ℝ) (k : ℕ)
    (hr : ∀ d ∈ (s.prodPrimes z).divisors, |s.rem d| ≤ s.omega d) :
    (∑ d ∈ (s.prodPrimes z).divisors with d.primeFactors.card ≤ k, |s.rem d|) ≤
      (1+∑ p∈(s.prodPrimes z).primeFactors, s.omega p)^k := by
  let P := s.prodPrimes z
  have hP : Squarefree P := s.prodPrimes_squarefree z
  apply le_trans _ (sum_powerset_prod_card_le P.primeFactors s.omega
    (fun p hp => s.omega_nonneg_of_prime p (Nat.prime_of_mem_primeFactors hp)) k)
  apply (Finset.sum_le_sum (fun d hd => hr d (mem_filter.mp hd).1)).trans_eq
  rw [Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero)
  · intro a ha b hb he
    have h₁ := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have h₂ := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [←Nat.prod_primeFactors_of_squarefree h₁,←Nat.prod_primeFactors_of_squarefree h₂,he]
  · intro T hT
    have hsub := mem_powerset.mp hT
    have hd := Finset.prod_dvd_prod_of_subset T P.primeFactors (fun p => p) hsub
    rw [Nat.prod_primeFactors_of_squarefree hP] at hd
    exact ⟨∏ p∈T,p,Nat.mem_divisors.mpr ⟨hd,hP.ne_zero⟩,
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)⟩
  · intro d hd
    have hsq := hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [← s.omega_mult.map_prod_of_subset_primeFactors d d.primeFactors subset_rfl,
      Nat.prod_primeFactors_of_squarefree hsq]

end AnalyticNumberTheory.SieveMethods
