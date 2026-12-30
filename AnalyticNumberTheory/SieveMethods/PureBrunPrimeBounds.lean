import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! # Uniform prime estimates for the pure Brun sieve -/

noncomputable section
open Finset Filter Real
namespace AnalyticNumberTheory.SieveMethods
open AnalyticNumberTheory.PrimeDistribution

/-- The sum of the prime reciprocals up to z is at most 1+log log z
for large z. The constant one comes from γ < 1 in Mertens' product. -/
theorem eventually_sum_inv_primeFinset_le :
    ∀ᶠ z : ℝ in atTop, (∑ p∈primeFinset z,(p:ℝ)⁻¹) ≤ 1+Real.log (Real.log z) := by
  have hγ : Real.exp (-1) < Real.exp (-Real.eulerMascheroniConstant) :=
    Real.exp_lt_exp.mpr (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])
  filter_upwards [mertens_third_theorem_tendsto.eventually_const_lt hγ,
    eventually_gt_atTop (1:ℝ)] with z h hz
  have hp (p : ℕ) (h : p∈primeFinset z) : 0 < 1-(p:ℝ)⁻¹ := by
    have h₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeFinset_iff.mp h).1.one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)
  have hprod := Finset.prod_pos hp
  have hlog := Real.log_lt_log (Real.exp_pos _) h
  change Real.log (Real.exp (-1)) < Real.log (Real.log z * ∏ p∈primeFinset z, (1-(p:ℝ)⁻¹)) at hlog
  rw [Real.log_exp,Real.log_mul (Real.log_pos hz).ne' hprod.ne',
    Real.log_prod (fun p h => (hp p h).ne')] at hlog
  calc
    _ ≤ ∑ p∈primeFinset z, -Real.log (1-(p:ℝ)⁻¹) := Finset.sum_le_sum fun p h => by
        linarith [Real.log_le_sub_one_of_pos (hp p h)]
    _ ≤ _ := by rw [Finset.sum_neg_distrib]; linarith

/-- The total size of at most A excluded classes per sieving prime,
plus one, is eventually at most the cutoff z. -/
theorem eventually_one_add_sum_omega_le {A : ℝ} (hA : 0 < A) :
    ∀ᶠ z : ℝ in atTop, ∀ s : SieveData,
      (∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z) →
      (∀ p∈(s.prodPrimes z).primeFactors, s.omega p ≤ A) →
      1+∑ p∈(s.prodPrimes z).primeFactors,s.omega p ≤ z := by
  let C := 2*Real.log 4+2
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2*A*C),
    eventually_ge_atTop (2:ℝ)] with z h hz
  intro s hpz hω
  have hz' : 1 < z := by linarith
  have hl := Real.log_pos hz'
  have hsub : (s.prodPrimes z).primeFactors ⊆ primeFinset z := fun p hp =>
    mem_primeFinset_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpz p hp⟩
  have hπ : A*primePi z ≤ z/2 := by
    apply (mul_le_mul_of_nonneg_left (primePi_le_explicit hz') hA.le).trans
    change A*(C*(z/Real.log z)) ≤ z/2
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ z by linarith)]
  have hcard : ((s.prodPrimes z).primeFactors.card:ℝ) ≤ primePi z := by
    rw [primePi_eq_card_primesLE]
    exact Nat.cast_le.mpr (card_le_card hsub)
  have hsum := Finset.sum_le_sum hω
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  linarith only [hπ,hz,hsum,mul_le_mul_of_nonneg_left hcard hA.le]

/-- For at most A classes per prime and local survival at least 1/B,
the logarithm of the reciprocal sieve product is at most AB(1+log log z).
The threshold is independent of the sifting set and its local densities. -/
theorem eventually_log_inv_eulerProd_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ z : ℝ in atTop, ∀ s : SieveData,
      (∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z) →
      (∀ p∈(s.prodPrimes z).primeFactors, s.omega p ≤ A) →
      (∀ p∈(s.prodPrimes z).primeFactors, B⁻¹ ≤ 1-s.density p) →
      Real.log ((s.eulerProd z)⁻¹) ≤ A*B*(1+Real.log (Real.log z)) := by
  filter_upwards [eventually_sum_inv_primeFinset_le] with z h
  intro s hpz hω hbound
  have hsub : (s.prodPrimes z).primeFactors ⊆ primeFinset z := fun p hp =>
    mem_primeFinset_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpz p hp⟩
  have hpos (p : ℕ) (hp : p∈(s.prodPrimes z).primeFactors) :
      0 < 1-s.density p := (inv_pos.mpr hB).trans_le (hbound p hp)
  rw [Real.log_inv,SieveData.eulerProd,Real.log_prod (fun p hp => (hpos p hp).ne'),
    ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ p∈(s.prodPrimes z).primeFactors,A*B*(p:ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hv := hpos p hp
      have hi : (1-s.density p)⁻¹ ≤ B := by simpa using inv_anti₀ (inv_pos.mpr hB) (hbound p hp)
      have hd : s.density p ≤ A/(p:ℝ) := div_le_div_of_nonneg_right (hω p hp) (Nat.cast_nonneg p)
      have h₀ := s.density_nonneg_of_prime (Nat.prime_of_mem_primeFactors hp)
      calc
        _ = Real.log ((1-s.density p)⁻¹) := (Real.log_inv _).symm
        _ ≤ (1-s.density p)⁻¹-1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
        _ = s.density p*(1-s.density p)⁻¹ := by field_simp; ring
        _ ≤ A/(p:ℝ)*B := mul_le_mul hd hi (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans h) (by positivity)

end AnalyticNumberTheory.SieveMethods
