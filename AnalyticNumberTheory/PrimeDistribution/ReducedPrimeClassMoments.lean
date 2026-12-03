import AnalyticNumberTheory.PrimeDistribution.ProgressionDiscrepancies
import AnalyticNumberTheory.PrimeDistribution.PrimeDivisorLogWeights

/-! # First moments of prime sums over reduced residue classes -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- A prime class sum written over the common set of primes up to the cutoff. -/
theorem primeClassSum_eq_primesLE_filter (W : ℕ → ℝ) (x : ℝ) (q a : ℕ) :
    primeClassSum W x q a = ∑ p ∈ Nat.primesLE ⌊x⌋₊ with p ≡ a [MOD q], W p := by
  unfold primeClassSum
  congr 1
  ext p
  simp only [mem_filter,mem_Icc,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_,hle⟩,hp,ha⟩
    exact ⟨⟨hle,hp⟩,ha⟩
  · rintro ⟨⟨hle,hp⟩,ha⟩
    exact ⟨⟨hp.pos,hle⟩,hp,ha⟩

/-- Grouping by the least nonnegative residue gives an exact weighted first
moment. The auxiliary weight F can itself be a second prime class sum. -/
theorem sum_reduced_primeClassSum_mul (W F : ℕ → ℝ) (x : ℝ) {q : ℕ} (hq : 0 < q) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), primeClassSum W x q a * F a) =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p.Coprime q), W p * F (p%q) := by
  let P := Nat.primesLE ⌊x⌋₊
  let S := P.filter (fun p => p.Coprime q)
  let R := (range q).filter (fun a => a.Coprime q)
  have hmap (p : ℕ) (hp : p ∈ S) : p%q ∈ R := mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ hq),(ZMod.coprime_mod_iff_coprime p q).mpr (mem_filter.mp hp).2⟩
  change (∑ a ∈ R, _) = ∑ p ∈ S, _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_filter.mp ha
  have hf : (P.filter fun p => p ≡ a [MOD q]) = (S.filter fun p => p%q=a) := by
    ext p
    simp only [S,mem_filter,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp ha'.1)]
    constructor
    · rintro ⟨hp,hr⟩
      exact ⟨⟨hp,(ZMod.coprime_mod_iff_coprime p q).mp (hr ▸ ha'.2)⟩,hr⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [primeClassSum_eq_primesLE_filter,show Nat.primesLE ⌊x⌋₊ = P from rfl,hf,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

/-- The total of θ over reduced classes omits exactly the primes dividing q. -/
theorem sum_reduced_thetaAP (x : ℝ) {q : ℕ} (hq : 0 < q) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), thetaAP x q a) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊ with p.Coprime q, Real.log p := by
  simpa only [primeClassSum_log,mul_one] using
    sum_reduced_primeClassSum_mul (fun p => Real.log p) (fun _ => 1) x hq

/-- The excluded primes in a reduced-residue sum are precisely the prime
divisors of the modulus up to the cutoff. -/
theorem primesLE_filter_not_coprime (N q : ℕ) [NeZero q] :
    ((Nat.primesLE N).filter fun p => ¬p.Coprime q) = q.primeFactors.filter (· ≤ N) := by
  ext p
  simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hn⟩
    exact ⟨⟨hp,of_not_not ((not_congr hp.coprime_iff_not_dvd).mp hn),NeZero.ne q⟩,hpN⟩
  · rintro ⟨⟨hp,hd,_⟩,hpN⟩
    exact ⟨⟨hpN,hp⟩,fun hc => hp.coprime_iff_not_dvd.mp hc hd⟩

/-- The missing logarithmic weight of the primes dividing q is between zero
and log q, including when q = 1. -/
theorem theta_sub_sum_reduced_thetaAP (x : ℝ) (q : ℕ) [NeZero q] :
    let D := Chebyshev.theta x-∑ a ∈ (range q).filter (fun a => a.Coprime q), thetaAP x q a
    0 ≤ D ∧ D ≤ Real.log q := by
  rw [sum_reduced_thetaAP x (NeZero.pos q),Chebyshev.theta_eq_sum_primesLE]
  let P := Nat.primesLE ⌊x⌋₊
  have h := sum_filter_add_sum_filter_not P (fun p => p.Coprime q) (fun p => Real.log p)
  have hsub : (P.filter fun p => ¬ p.Coprime q) ⊆ q.primeFactors := by
    dsimp only [P]
    rw [primesLE_filter_not_coprime]
    exact filter_subset ..
  have hp₀ {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log p) hsub
    (fun p hp _ => hp₀ (Nat.prime_of_mem_primeFactors hp))).trans (sum_log_primeFactors_le q)
  have hl : 0 ≤ ∑ p ∈ P with ¬ p.Coprime q, Real.log p :=
    sum_nonneg fun _ hp => hp₀ (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
  change 0 ≤ (∑ p ∈ P, Real.log p)-(∑ p ∈ P with p.Coprime q, Real.log p) ∧
    (∑ p ∈ P, Real.log p)-(∑ p ∈ P with p.Coprime q, Real.log p) ≤ Real.log q
  constructor <;> linarith only [h,hu,hl]

end AnalyticNumberTheory.PrimeDistribution
