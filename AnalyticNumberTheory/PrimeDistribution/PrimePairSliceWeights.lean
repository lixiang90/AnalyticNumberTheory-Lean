import AnalyticNumberTheory.PrimeDistribution.PrimePairDivisorSwitch
import AnalyticNumberTheory.PrimeDistribution.StrictProgressionEndpoints
import AnalyticNumberTheory.PrimeDistribution.LinearPrimeWeights

/-! # Arithmetic progression weights for a slice of the prime-pair correlation -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- Fixing the larger prime gives a strict θ sum with threshold (p−h)₊.
Only primes coprime to the modulus can contribute. -/
theorem primePairSlice_eq_strictThetaAP {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (q : ℕ) :
    primePairSlice x h q = ∑ p ∈ Nat.primesLE ⌊x⌋₊ with p.Coprime q,
      Real.log p*strictThetaAP (max ((p : ℝ)-h) 0) q p := by
  let P := Nat.primesLE ⌊x⌋₊
  let F (p : ℕ) := ∑ r ∈ P with r < p ∧ r ≡ p [MOD q] ∧ h < (p : ℝ)-r, Real.log p*Real.log r
  have hzero (p : ℕ) (hp : p ∈ P) (hn : p ∉ P.filter (fun p => p.Coprime q)) : F p = 0 := by
    apply sum_eq_zero
    intro r hr
    obtain ⟨hrP,hrp,hm,_⟩ := mem_filter.mp hr
    exact (hn (mem_filter.mpr ⟨hp,coprime_of_distinct_congruent_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hrP) hrp.ne hm⟩)).elim
  change (∑ p ∈ P, F p)=_
  rw [←sum_subset (filter_subset (fun p => p.Coprime q) P) hzero]
  apply sum_congr rfl
  intro p hp
  have hpP : p ∈ P := (mem_filter.mp hp).1
  have hpx := (Nat.cast_le.mpr (Nat.mem_primesLE.mp hpP).1).trans (Nat.floor_le hx)
  let y := max ((p : ℝ)-h) 0
  have hyx : y ≤ x := max_le (by linarith) hx
  rw [strictThetaAP_eq_filter hyx,mul_sum]
  dsimp only [F]
  apply sum_congr _ (fun _ _ => rfl)
  ext r
  simp only [mem_filter]
  constructor
  · rintro ⟨hr,_,hm,hd⟩
    exact ⟨hr,(show (r : ℝ) < p-h by linarith).trans_le (le_max_left ..),hm⟩
  · rintro ⟨hr,hlt,hm⟩
    have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hr).pos
    have hlt' : (r : ℝ) < p-h := (lt_max_iff.mp hlt).resolve_right (not_lt.mpr hr₀.le)
    have hrp : (r : ℝ) < p := by linarith
    exact ⟨hr,Nat.cast_lt.mp hrp,hm,by linarith⟩

/-- The linear prime weight contributed by the primes dividing q is at most
x log q, uniformly in the nonnegative threshold h. -/
theorem primeLinearWeightSum_sub_reduced {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (q : ℕ) [NeZero q] :
    let F := ∑ p ∈ Nat.primesLE ⌊x⌋₊ with p.Coprime q, Real.log p*max ((p : ℝ)-h) 0
    0 ≤ primeLinearWeightSum x h-F ∧ primeLinearWeightSum x h-F ≤ x*Real.log q := by
  let P := Nat.primesLE ⌊x⌋₊
  let S := P.filter (fun p => ¬p.Coprime q)
  let W (p : ℕ) := Real.log p*max ((p : ℝ)-h) 0
  have he := sum_filter_add_sum_filter_not P (fun p => p.Coprime q) W
  have hsub : S ⊆ q.primeFactors := by
    dsimp only [S,P]
    rw [primesLE_filter_not_coprime]
    exact filter_subset ..
  have logpos {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have h₀ : 0 ≤ ∑ p ∈ S, W p := sum_nonneg fun p hp =>
    mul_nonneg (logpos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)) (le_max_right ..)
  have hu : (∑ p ∈ S, W p) ≤ x*Real.log q := calc
    _ ≤ ∑ p ∈ S, Real.log p*x := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hP,_⟩ := mem_filter.mp hp
      have hp' := Nat.mem_primesLE.mp hP
      have hpx := (Nat.cast_le.mpr hp'.1).trans (Nat.floor_le hx)
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) hx) (logpos hp'.2)
    _ = (∑ p ∈ S, Real.log p)*x := (sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log p)
      hsub (fun p hp _ => logpos (Nat.prime_of_mem_primeFactors hp))).trans (sum_log_primeFactors_le q)) hx).trans_eq (mul_comm ..)
  change 0 ≤ (∑ p ∈ P, W p)-(∑ p ∈ P with p.Coprime q, W p) ∧
    (∑ p ∈ P, W p)-(∑ p ∈ P with p.Coprime q, W p) ≤ x*Real.log q
  change (∑ p ∈ P with p.Coprime q, W p)+(∑ p ∈ S, W p)=∑ p ∈ P, W p at he
  constructor <;> linarith only [he,h₀,hu]

end AnalyticNumberTheory.PrimeDistribution
