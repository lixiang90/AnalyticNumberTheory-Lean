import AnalyticNumberTheory.SieveMethods.BrunTitchmarshReduction
import AnalyticNumberTheory.SieveMethods.IntervalSieve

/-! # Finite wheel sieve for primes in progressions

Legendre inclusion-exclusion gives a discrepancy of at most one per divisor
in a real interval. Selberg's translation retains the totient density for
an arbitrary modulus.
-/
noncomputable section
open Finset Real
open AnalyticNumberTheory.PrimeDistribution
namespace AnalyticNumberTheory.SieveMethods

/-- A real interval contains at most its wheel density times its length
plus one unit of discrepancy per squarefree divisor of the wheel. -/
theorem bt_wheel_interval {x u : ℝ} (hx : 0≤x) (hu : 0≤u) (z : ℝ) :
    (siftedCountOf (Ioc ⌊x⌋₊ ⌊x+u⌋₊) (primeProd z):ℝ) ≤
      u*(∏ p∈primeFinset z,(1-(p:ℝ)⁻¹)) + (2:ℝ)^(primeFinset z).card := by
  have h := (abs_le.mp (interval_eratosthenes_discrepancy hx hu z)).2
  linarith only [h]

/-- The wheel majorant for the prime-progression counting function. The
additive prime count includes all primes at or below the wheel cutoff. -/
theorem brun_titchmarsh_wheel {x y : ℝ} {q a : ℕ} (hx : 0≤x) (hy : 0<y)
    (hq : 1≤q) (z : ℝ) :
    (piAP (x+y) q a-piAP x q a)*(q.totient:ℝ) ≤ q*
      ((y/q)*(∏ p∈primeFinset z,(1-(p:ℝ)⁻¹)) + 2^(primeFinset z).card+(primeFinset z).card) := by
  apply brun_titchmarsh_of_rough_interval hx hy hq z
  intro t ht T hI hr
  have hsub : T⊆(Ioc ⌊t⌋₊ ⌊t+y/q⌋₊).filter (fun n : ℕ => Nat.Coprime n (primeProd z)) := by
    intro n hn
    refine mem_filter.mpr ⟨hI hn,?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hh
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hh
    have hdW := hpd.trans (Nat.gcd_dvd_right ..)
    exact hr n hn p hp.one_lt ((prime_dvd_primeProd_iff hp).mp hdW)
      (hpd.trans (Nat.gcd_dvd_left ..))
  have hcount : (T.card:ℝ)≤siftedCountOf (Ioc ⌊t⌋₊ ⌊t+y/q⌋₊) (primeProd z) := by
    exact_mod_cast card_le_card hsub
  exact hcount.trans (bt_wheel_interval ht (div_nonneg hy.le (Nat.cast_nonneg _)) z)

end AnalyticNumberTheory.SieveMethods
