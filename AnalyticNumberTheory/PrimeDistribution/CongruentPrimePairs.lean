import AnalyticNumberTheory.PrimeDistribution.ThetaProgressionVariance

/-! # The diagonal and distinct prime pairs in a progression second moment -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- The sum of log(p) log(r) over ordered pairs of distinct congruent primes
up to x. For positive q such pairs automatically lie in a reduced class. -/
def congruentPrimePairSum (x : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ r ∈ Nat.primesLE ⌊x⌋₊ with r ≠ p ∧ r ≡ p [MOD q],
    Real.log p * Real.log r

/-- Distinct congruent primes both lie in a reduced residue class. -/
theorem coprime_of_distinct_congruent_primes {p r q : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hne : r ≠ p) (hmod : r ≡ p [MOD q]) : p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hpr : p ∣ r := (hmod.dvd_iff hd).mpr dvd_rfl
  exact hne (((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one).symm

/-- The second moment over the reduced classes is the diagonal prime sum
with p coprime to q plus the full off-diagonal ordered prime-pair sum. -/
theorem thetaProgressionSquareSum_eq_diagonal_add_pairs (x : ℝ) {q : ℕ} (hq : 0 < q) :
    thetaProgressionSquareSum x q =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊ with p.Coprime q, (Real.log p)^2)+congruentPrimePairSum x q := by
  let P := Nat.primesLE ⌊x⌋₊
  let J (p : ℕ) := ∑ r ∈ P with r ≠ p ∧ r ≡ p [MOD q], Real.log p*Real.log r
  have hgroup := sum_reduced_primeClassSum_mul (fun p => Real.log p) (thetaAP x q) x hq
  simp only [primeClassSum_log,←sq] at hgroup
  have hpairs : (∑ p ∈ P.filter (fun p => p.Coprime q), J p) = congruentPrimePairSum x q := by
    apply sum_subset (filter_subset ..)
    intro p hp hbad
    apply sum_eq_zero
    intro r hr
    obtain ⟨hrP,hne,hm⟩ := mem_filter.mp hr
    exact (hbad (mem_filter.mpr ⟨hp,coprime_of_distinct_congruent_primes
      (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hrP) hne hm⟩)).elim
  change (∑ a ∈ _, (thetaAP x q a)^2) = _
  rw [hgroup,←hpairs,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hpP : p ∈ P := (mem_filter.mp hp).1
  let T := P.filter (fun r => r ≡ p [MOD q])
  have he : p ∈ T := mem_filter.mpr ⟨hpP,Nat.ModEq.rfl⟩
  have hT : T.erase p=P.filter (fun r => r ≠ p ∧ r ≡ p [MOD q]) := by
    ext r
    simp only [T,mem_erase,mem_filter]
    tauto
  have hf : (P.filter fun r => r ≡ p%q [MOD q])=T := by
    dsimp only [T]
    apply filter_congr
    intro r _
    exact ⟨fun h => h.trans (Nat.mod_modEq p q),fun h => h.trans (Nat.mod_modEq p q).symm⟩
  have hθ : thetaAP x q (p%q)=∑ r ∈ T, Real.log r := by
    rw [← primeClassSum_log,primeClassSum_eq_primesLE_filter,hf]
  rw [hθ,mul_sum,←sum_erase_add T (fun r => Real.log p*Real.log r) he,hT]
  dsimp only [J]
  ring

end AnalyticNumberTheory.PrimeDistribution
