import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import AnalyticNumberTheory.SieveMethods.SelbergSieve

/-! # Remainders for Brun's sieve of the pairs n, 2N−n -/

noncomputable section
open Finset Real
namespace AnalyticNumberTheory.SieveMethods
open Classical

/-- At a prime, sieving n(2N−n) removes at most as many classes as
sieving n(n+2). The two classes coincide whenever the prime divides 2N. -/
theorem goldbachOmega_le_twinOmega_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    goldbachOmega N p ≤ twinOmega p := by
  rw [goldbachOmega_prime N hp,twinOmega_prime hp]
  by_cases h : p=2 <;> simp [h] <;> split_ifs <;> norm_num

/-- Brun sieve data for n(2N−n), 1 ≤ n ≤ N, with real prime cutoff z. -/
def goldbachBrunData (N : ℕ) : SieveData where
  A := (Icc 1 N).image (fun n => n*(2*N-n))
  prodPrimes := primeProd
  prodPrimes_squarefree := primeProd_squarefree
  X := N
  omega := goldbachOmega N
  omega_mult := goldbachOmega_isMultiplicative N
  omega_nonneg_of_prime := fun p hp => by rw [goldbachOmega_prime N hp]; split_ifs <;> norm_num
  omega_lt_of_prime := fun p hp => (goldbachOmega_le_twinOmega_prime N hp).trans_lt (twinOmega_lt_of_prime p hp)

/-- At squarefree moduli the uniform error is at most the number of
allowed root classes. This uses the same Chinese-remainder count as
the Selberg sieve for the sequence. -/
theorem abs_goldbachBrunData_rem_le (N : ℕ) {d : ℕ} (hd : Squarefree d) :
    |(goldbachBrunData N).rem d| ≤ goldbachOmega N d := by
  have h := abs_goldbachSieve_rem_le N 0 hd
  rw [BoundingSieve.rem,multSum_eq_card_of_weights_one (fun _ => rfl)] at h
  change |(_ : ℝ)-selbergDensityOmega (goldbachOmega N) d*(N:ℝ)| ≤ _ at h
  rw [selbergDensityOmega_apply hd.ne_zero] at h
  exact h

/-- The error at a squarefree modulus is bounded by 2^ω(d), uniformly
in the target 2N. -/
theorem abs_goldbachBrunData_rem_le_two_pow (N : ℕ) {d : ℕ} (hd : Squarefree d) :
    |(goldbachBrunData N).rem d| ≤ (2:ℝ)^d.primeFactors.card := by
  apply (abs_goldbachBrunData_rem_le N hd).trans
  rw [goldbachOmega_apply_ne_zero N hd.ne_zero,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (by intros; split_ifs <;> norm_num) (by intros; split_ifs <;> norm_num)

end AnalyticNumberTheory.SieveMethods
