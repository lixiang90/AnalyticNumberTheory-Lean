import AnalyticNumberTheory.SieveMethods.EratosthenesError
import AnalyticNumberTheory.SieveMethods.LinearSieveBranches
import AnalyticNumberTheory.SieveMethods.LinearSieveTransition

/-! # Buchstab decompositions of signed divisor errors -/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace AnalyticNumberTheory.SieveMethods

/-- In the subsequence of multiples of q, the signed error below z
sums the original errors at qd, weighted by μ(d). -/
def signedSieveErrorBelow (P : Finset ℕ) (r : ℕ → ℝ) (q : ℕ) (z : ℝ) : ℝ :=
  ∑ d∈(sieveProductBelow P z).divisors,(μ d:ℝ)*r (q*d)

/-- Exact sieve formula on multiples of q when the remaining
sieving primes are coprime to q. -/
theorem siftedCountOf_multiples_eq_main_add_error (s : SieveData) {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) {q : ℕ} {z : ℝ} (hq : q.Coprime (sieveProductBelow P z)) :
    (siftedCountOf (sieveMultiple s.A q) (sieveProductBelow P z):ℝ) =
      s.X*s.density q*sieveEulerBelow P s.density z + signedSieveErrorBelow P s.rem q z := by
  let t := (s.atMultiple q).withPrimeSet hP
  have hV : t.eulerProd z = sieveEulerBelow P s.density z := by
    change (∏ p∈(sieveProductBelow P z).primeFactors, (1-s.density p)) = _
    rw [sieveProductBelow_primeFactors hP]
    rfl
  have hr : t.legendreError z = signedSieveErrorBelow P s.rem q z := by
    unfold SieveData.legendreError signedSieveErrorBelow
    refine Finset.sum_congr rfl fun d hd => ?_
    exact congrArg ((μ d:ℝ) * ·) (s.atMultiple_rem (hq.of_dvd_right (Nat.dvd_of_mem_divisors hd)))
  have h := t.siftedCount_eq_main_add_error z
  rw [hV,hr] at h
  exact h

private theorem coprime_below_self {P : Finset ℕ} (hP : ∀ p∈P,p.Prime) {p : ℕ} (hp : p∈P) :
    p.Coprime (sieveProductBelow P p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqp,hlt⟩ := mem_filter.mp hq
  exact (Nat.coprime_primes (hP p hp) (hP q hqp)).mpr (by exact_mod_cast (ne_of_gt hlt))

/-- Buchstab's identity for the signed remainder, allowing any function r
and any fixed outer multiplier q. Each newly admitted prime reverses
the sign, because the other primes in its branch are strictly smaller. -/
theorem signedSieveErrorBelow_sub {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (r : ℕ → ℝ) (q : ℕ) {w z : ℝ} (hwz : w ≤ z) :
    signedSieveErrorBelow P r q w - signedSieveErrorBelow P r q z =
      ∑ p∈sievePrimeWindow P w z,signedSieveErrorBelow P r (q*p) p := by
  let R := fun d : ℕ => (μ d:ℝ)*r (q*d)
  have h := sieve_divisor_budget_window (P := P) R 1 hwz
  rw [sieve_divisor_budget_eq hP R 1 w,sieve_divisor_budget_eq hP R 1 z] at h
  have he (p : ℕ) (hp : p ∈ sievePrimeWindow P w z) :
      (∑ T∈(sievePrimesBelow P p).powerset,R ((1*p)*∏ a∈T,a)) =
        -signedSieveErrorBelow P r (q*p) p := by
    rw [sieve_divisor_budget_eq hP R (1*p) p,one_mul,signedSieveErrorBelow,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hpP := (mem_filter.mp hp).1
    have hc := (coprime_below_self hP hpP).of_dvd_right (Nat.dvd_of_mem_divisors hd)
    dsimp [R]
    rw [isMultiplicative_moebius.map_mul_of_coprime hc,moebius_apply_prime (hP p hpP),
      Int.cast_mul,Int.cast_neg,Int.cast_one,mul_assoc q]
    ring
  rw [Finset.sum_congr rfl he,Finset.sum_neg_distrib] at h
  simp only [one_mul,R] at h
  unfold signedSieveErrorBelow at h ⊢
  linarith only [h]

/-- Starting at the empty sieve gives the full expansion by the
largest prime factor, including the term r(q) at the empty product. -/
theorem signedSieveErrorBelow_eq_sub_sum {P : Finset ℕ} (hP : ∀ p∈P,p.Prime)
    (r : ℕ → ℝ) (q : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    signedSieveErrorBelow P r q z = r q -
      ∑ p∈sievePrimesBelow P z,signedSieveErrorBelow P r (q*p) p := by
  have hlo (p : ℕ) (hp : p∈P) : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hnil : sievePrimesBelow P 2 = ∅ := by
    ext p; simp only [sievePrimesBelow,mem_filter,notMem_empty,iff_false]
    exact fun h => (hlo p h.1).not_gt h.2
  have he : signedSieveErrorBelow P r q 2 = r q := by
    simp [signedSieveErrorBelow,sieveProductBelow,hnil]
  have hw : sievePrimeWindow P 2 z = sievePrimesBelow P z := by
    ext p; simp only [sievePrimeWindow,sievePrimesBelow,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hlo p h.1,h.2⟩⟩
  have h := signedSieveErrorBelow_sub hP r q hz
  rw [he,hw] at h
  linarith only [h]

end AnalyticNumberTheory.SieveMethods
