import AnalyticNumberTheory.SieveMethods.IntervalSieve
import AnalyticNumberTheory.SieveMethods.RoughHarmonic

/-! # Elementary prime counts by the sieve of Eratosthenes -/

noncomputable section
open Finset
open AnalyticNumberTheory.PrimeDistribution
namespace AnalyticNumberTheory.SieveMethods

/-- Every prime of (x,x+u] above z survives sieving by the primes
through z. There are at most π(z) exceptions, including the endpoint z. -/
theorem primePi_sub_le_interval_siftedCount_add {x u : ℝ} (hu : 0 ≤ u) (z : ℝ) :
    primePi (x+u) - primePi x ≤
    (siftedCountOf (Ioc ⌊x⌋₊ ⌊x+u⌋₊) (primeProd z):ℝ) + primePi z := by
  let S := (Ioc ⌊x⌋₊ ⌊x+u⌋₊).filter (fun n => n.Coprime (primeProd z))
  have hsub : primeFinset (x+u) \ primeFinset x ⊆ S ∪ primeFinset z := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases hpz : (p:ℝ) ≤ z
    · exact mem_union_right _ (mem_primeFinset_iff.mpr ⟨hpr,hpz⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,hle⟩,hpr.coprime_iff_not_dvd.mpr ?_⟩
    · exact lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    · exact fun hd => hpz ((prime_dvd_primeProd_iff hpr).mp hd)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hmono : primeFinset x ⊆ primeFinset (x+u) :=
    Nat.primesLE_mono (Nat.floor_mono (le_add_of_nonneg_right hu))
  rw [card_sdiff_of_subset hmono] at hle
  have hreal : ((primeFinset (x+u)).card:ℝ) - (primeFinset x).card ≤
      (S.card:ℝ) + (primeFinset z).card := by
    rw [← Nat.cast_sub (card_le_card hmono)]
    exact_mod_cast hle
  simpa only [primeFinset,Nat.primesLE_card_eq_primeCounting,primePi,siftedCountOf,S] using hreal

/-- An elementary upper bound for the number of primes in a translated
interval. Only the finite Euler product bound and inclusion-exclusion
are used. -/
theorem eratosthenes_primePi_interval {x u z : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hz : 1 < z) :
    primePi (x+u) - primePi x ≤ u / Real.log z + (2:ℝ)^⌊z⌋₊.primeCounting + primePi z := by
  have h := (abs_le.mp (interval_eratosthenes_discrepancy hx hu z)).2
  rw [show (primeFinset z).card = ⌊z⌋₊.primeCounting from Nat.primesLE_card_eq_primeCounting _] at h
  have hp := mul_le_mul_of_nonneg_left (prime_survival_prod_le_inv_log hz) hu
  rw [← div_eq_mul_inv] at hp
  exact (primePi_sub_le_interval_siftedCount_add (x := x) hu z).trans
    (add_le_add (by linarith only [h,hp]) le_rfl)

/-- Sieving (0,x] at any level z > 1 gives π(x) ≤ x/log z + 2^π(z) + π(z). -/
theorem eratosthenes_primePi_le {x z : ℝ} (hx : 0 ≤ x) (hz : 1 < z) :
    primePi x ≤ x / Real.log z + (2:ℝ)^⌊z⌋₊.primeCounting + primePi z := by
  have h0 : primePi 0 = 0 := by simp [primePi]
  simpa only [zero_add,h0,sub_zero] using eratosthenes_primePi_interval le_rfl hx hz

end AnalyticNumberTheory.SieveMethods
