import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import AnalyticNumberTheory.SieveMethods.PrimePairDenominatorMean
import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! # The dimension-two sieve product for two residue classes -/

noncomputable section

open Finset Filter Real
open scoped Topology

namespace AnalyticNumberTheory.SieveMethods

/-- An Euler product indexed by the subtype of primes has the same limit
when its factors are taken over all primes up to a real cutoff. -/
theorem tendsto_primeFinset_prod_of_hasProd {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℕ → M} {c : M} (hc : HasProd (fun p : Nat.Primes => f p.val) c) :
    Tendsto (fun z : ℝ => ∏ p ∈ primeFinset z, f p) atTop (𝓝 c) := by
  let S (z : ℝ) := (primeFinset z).subtype Nat.Prime
  have hS : Tendsto S atTop atTop := by
    refine tendsto_atTop.2 fun Q => ?_
    filter_upwards [eventually_ge_atTop ((Q.sup (fun p : Nat.Primes => p.val) : ℕ) : ℝ)] with z hz
    intro p hp
    apply Finset.mem_subtype.mpr
    exact mem_primeFinset_iff.mpr ⟨p.property, (Nat.cast_le.mpr (Finset.le_sup hp)).trans hz⟩
  have h (z : ℝ) : (∏ p ∈ S z, f p.val) = ∏ p ∈ primeFinset z, f p := by
    apply Finset.prod_bij (fun p _ => p.val)
    · exact fun p hp => Finset.mem_subtype.mp hp
    · exact fun p _ q _ hpq => Subtype.ext hpq
    · intro p hp
      exact ⟨⟨p,(mem_primeFinset_iff.mp hp).1⟩,Finset.mem_subtype.mpr hp,rfl⟩
    · intros; rfl
  exact (hc.comp hS).congr (fun z => h z)

/-- The worst local sieve product for an even prime pair removes one
class at two and two classes at every odd prime. -/
def binarySieveProduct (z : ℝ) : ℝ :=
  ∏ p ∈ primeFinset z, (1 - twinOmega p/(p : ℝ))

/-- The sieve for the pair n,n+2 has precisely the two-residue product. -/
theorem twinSieveData_eulerProd (x z : ℝ) : (twinSieveData x).eulerProd z = binarySieveProduct z := by
  change (∏ p ∈ (primeProd z).primeFactors, (1 - twinOmega p/(p : ℝ))) = _
  rw [primeFactors_primeProd]
  rfl

/-- The two-residue sieve product is strictly positive at every cutoff. -/
theorem binarySieveProduct_pos (z : ℝ) : 0 < binarySieveProduct z := by
  rw [← twinSieveData_eulerProd 0]; exact SieveData.eulerProd_pos _ _

/-- The two-residue sieve product is bounded by one. -/
theorem binarySieveProduct_le_one (z : ℝ) : binarySieveProduct z ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp; exact sub_nonneg.mpr ((twinSieveData 0).density_lt_one_of_prime (mem_primeFinset_iff.mp hp).1).le
  · intro p hp; exact sub_le_self _ ((twinSieveData 0).density_nonneg_of_prime (mem_primeFinset_iff.mp hp).1)

private theorem binary_prime_factor {p : ℕ} (hp : p.Prime) :
    1 - twinOmega p/(p : ℝ) = (1-(p:ℝ)⁻¹)^2 * (if p=2 then 2 else 1-1/((p:ℝ)-1)^2) := by
  rw [twinOmega_prime hp]
  by_cases h : p=2
  · subst p; norm_num
  · rw [ite_eq_right h,ite_eq_right h]
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h₀ : (p:ℝ) ≠ 0 := by linarith
    have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring

/-- Splitting each prime factor leaves the square of Mertens' product
and a finite correction converging to twice the twin-prime constant. -/
theorem binarySieveProduct_factorization (z : ℝ) :
    binarySieveProduct z = (∏ p ∈ primeFinset z, (1-(p:ℝ)⁻¹))^2 *
      ∏ p ∈ primeFinset z, (if p=2 then 2 else 1-1/((p:ℝ)-1)^2) := by
  unfold binarySieveProduct
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => binary_prime_factor (mem_primeFinset_iff.mp hp).1

/-- The normalized two-residue sieve product tends to the positive
constant 2 exp(−2γ) C₂. -/
theorem tendsto_log_sq_mul_binarySieveProduct :
    Tendsto (fun z : ℝ => (Real.log z)^2 * binarySieveProduct z) atTop
      (𝓝 ((Real.exp (-Real.eulerMascheroniConstant))^2*(2*twinPrimeEulerConstant))) := by
  have hc := tendsto_primeFinset_prod_of_hasProd (f := fun p : ℕ =>
    if p=2 then 2 else 1-1/((p:ℝ)-1)^2) hasProd_goldbach_lower_factor
  have h := (PrimeDistribution.mertens_third_theorem_tendsto.pow 2).mul hc
  apply h.congr
  intro z
  rw [binarySieveProduct_factorization]
  dsimp only [primeFinset]
  ring

end AnalyticNumberTheory.SieveMethods
