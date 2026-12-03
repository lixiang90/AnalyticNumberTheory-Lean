import AnalyticNumberTheory.PrimeDistribution.CongruentPrimePairs
import AnalyticNumberTheory.DivisorProblems.ComplementaryDivisorCutoffs

/-! # Switching from large prime-pair moduli to small complementary divisors -/

noncomputable section

open Finset
open AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.PrimeDistribution

/-- Both orders of a pair of distinct primes give the same logarithmic
weight, so twice the sum over increasing pairs is the whole correlation. -/
theorem congruentPrimePairSum_eq_twice_ordered (x : ℝ) (q : ℕ) :
    congruentPrimePairSum x q = 2*∑ p ∈ Nat.primesLE ⌊x⌋₊,
      ∑ r ∈ Nat.primesLE ⌊x⌋₊ with r < p ∧ r ≡ p [MOD q], Real.log p*Real.log r := by
  let P := Nat.primesLE ⌊x⌋₊
  let w (p r : ℕ) := Real.log p*Real.log r
  let F (p r : ℕ) := if r < p ∧ r ≡ p [MOD q] then w p r else 0
  have he (p r : ℕ) : (if r ≠ p ∧ r ≡ p [MOD q] then w p r else 0)=F p r+F r p := by
    by_cases h : r ≡ p [MOD q]
    · have hs := h.symm
      rcases lt_trichotomy r p with hlt | rfl | hgt
      · simp [F,h,hs,hlt,hlt.ne,not_lt.mpr hlt.le]
      · simp [F]
      · simp [F,h,hs,hgt,hgt.ne',not_lt.mpr hgt.le,w,mul_comm]
    · have hs : ¬p ≡ r [MOD q] := fun e => h e.symm
      simp [F,h,hs]
  have hf : (∑ p ∈ P, ∑ r ∈ P, F r p) = ∑ p ∈ P, ∑ r ∈ P, F p r := sum_comm
  change (∑ p ∈ P, ∑ r ∈ P with r ≠ p ∧ r ≡ p [MOD q], w p r) = _
  simp only [sum_filter,he,sum_add_distrib]
  change (∑ p ∈ P, ∑ r ∈ P, F p r)+(∑ p ∈ P, ∑ r ∈ P, F r p) = 2*∑ p ∈ P, ∑ r ∈ P, F p r
  rw [hf,two_mul]

/-- The logarithmically weighted sum of increasing prime pairs congruent
modulo l whose difference is strictly greater than h. -/
def primePairSlice (x h : ℝ) (l : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,
    ∑ r ∈ Nat.primesLE ⌊x⌋₊ with r < p ∧ r ≡ p [MOD l] ∧ h < (p : ℝ)-r,
      Real.log p*Real.log r

/-- For q > Q, replace q dividing p−r by l=(p−r)/q. The exact transformed
sum has l ≤ x/Q, p ≡ r mod l, and the strict difference p−r > l Q. -/
theorem sum_large_modulus_prime_pairs_switch {x Q : ℝ} (hx : 0 ≤ x) (hQ : 0 < Q) :
    (∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, congruentPrimePairSum x q) =
      2*∑ l ∈ Icc 1 ⌊x/Q⌋₊, primePairSlice x ((l : ℝ)*Q) l := by
  let P := Nat.primesLE ⌊x⌋₊
  let S := Ioc ⌊Q⌋₊ ⌊x⌋₊
  let T := Icc 1 ⌊x/Q⌋₊
  let W (p r : ℕ) := Real.log p*Real.log r
  let H (q p r : ℕ) := if r < p ∧ r ≡ p [MOD q] then W p r else 0
  let F (l p r : ℕ) := if r < p ∧ r ≡ p [MOD l] ∧ (l : ℝ)*Q < (p : ℝ)-r then W p r else 0
  have swap (p r : ℕ) (hp : p ∈ P) : (∑ q ∈ S, H q p r) = ∑ l ∈ T, F l p r := by
    by_cases hr : r < p
    · have hd : 0 < p-r := Nat.sub_pos_of_lt hr
      have hdx : ((p-r : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr ((Nat.sub_le p r).trans (Nat.mem_primesLE.mp hp).1)).trans (Nat.floor_le hx)
      have hcount := card_large_divisors_eq_complementary hd hQ hdx
      have hm (k : ℕ) : (r ≡ p [MOD k]) ↔ k ∣ p-r := Nat.modEq_iff_dvd' hr.le
      simp only [H,F,hr,true_and,hm,←Nat.cast_sub hr.le,←sum_filter,sum_const,nsmul_eq_mul]
      rw [hcount]
    · simp [H,F,hr]
  simp_rw [congruentPrimePairSum_eq_twice_ordered]
  rw [←mul_sum]
  simp only [primePairSlice,sum_filter]
  change 2*(∑ q ∈ S, ∑ p ∈ P, ∑ r ∈ P, H q p r)=2*(∑ l ∈ T, ∑ p ∈ P, ∑ r ∈ P, F l p r)
  congr 1
  rw [sum_comm (s:=S) (t:=P),sum_comm (s:=T) (t:=P)]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm (s:=S) (t:=P),sum_comm (s:=T) (t:=P)]
  exact sum_congr rfl fun r _ => swap p r hp

end AnalyticNumberTheory.PrimeDistribution
