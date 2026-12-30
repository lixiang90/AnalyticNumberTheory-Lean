import AnalyticNumberTheory.SieveMethods.EratosthenesError
import AnalyticNumberTheory.SieveMethods.PureBrunEstimate

/-! # The sieve of a translated real interval -/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace AnalyticNumberTheory.SieveMethods

/-- The number of multiples in (a,b] is a difference of integer quotients. -/
theorem card_sieveMultiple_Ioc {a b d : ℕ} (hab : a≤b) :
    (sieveMultiple (Ioc a b) d).card=b/d-a/d := by
  let M := fun n => (range (n+1)).filter (fun k => k≠0 ∧ d∣k)
  have hsub : M a⊆M b := by
    intro k hk
    obtain ⟨hk,H⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hk; omega),H⟩
  have he : sieveMultiple (Ioc a b) d=M b \ M a := by
    ext k
    simp [sieveMultiple,M]
    omega
  rw [he,card_sdiff_of_subset hsub]
  exact congrArg₂ (·-·) (Nat.card_multiples' b d) (Nat.card_multiples' a d)

/-- The number of multiples in a nonnegative real interval of length u
is within one unit of u/d. -/
theorem abs_card_sieveMultiple_Ioc_sub_le_one {x u : ℝ} (hx : 0≤x) (hu : 0≤u) {d : ℕ} (hd : 0<d) :
    |((sieveMultiple (Ioc ⌊x⌋₊ ⌊x+u⌋₊) d).card:ℝ)-u*(d:ℝ)⁻¹|≤1 := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hm : ⌊x⌋₊≤⌊x+u⌋₊ := Nat.floor_mono (by linarith)
  rw [card_sieveMultiple_Ioc hm,Nat.cast_sub (Nat.div_le_div_right hm),←Nat.floor_div_natCast,
    ←Nat.floor_div_natCast,abs_le]
  have H := Nat.floor_le (div_nonneg (add_nonneg hx hu) hd'.le)
  have J := Nat.floor_le (div_nonneg hx hd'.le)
  have A := Nat.sub_one_lt_floor ((x+u)/d)
  have B := Nat.sub_one_lt_floor (x/d)
  rw [add_div] at H A ⊢
  rw [←div_eq_mul_inv]
  constructor <;> linarith

/-- Sieve on the integers of (x,x+u], with one forbidden class
at each prime and main mass equal to the real length u. -/
def intervalSieveData (x u : ℝ) : SieveData where
  A := Ioc ⌊x⌋₊ ⌊x+u⌋₊
  prodPrimes := primeProd
  prodPrimes_squarefree := primeProd_squarefree
  X := u
  omega := (ζ : ArithmeticFunction ℝ)
  omega_mult := isMultiplicative_zeta.natCast
  omega_nonneg_of_prime := fun _ hp => by simp [zeta_apply_ne hp.ne_zero]
  omega_lt_of_prime := fun p hp => by
    simp only [natCoe_apply,zeta_apply_ne hp.ne_zero,Nat.cast_one]
    exact_mod_cast hp.one_lt

/-- The interval has local survival product ∏(1−1/p) for p ≤ z. -/
theorem intervalSieveData_eulerProd (x u z : ℝ) :
    (intervalSieveData x u).eulerProd z = ∏ p∈primeFinset z,(1-(p:ℝ)⁻¹) := by
  change (∏ p∈(primeProd z).primeFactors,(1-(ζ : ArithmeticFunction ℝ) p/(p:ℝ))) = _
  rw [primeFactors_primeProd]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp [zeta_apply_ne (mem_primeFinset_iff.mp hp).1.ne_zero,one_div]

/-- The constants A=1, B=2 work uniformly in the starting point, length
and prime cutoff in the pure Brun sieve. -/
theorem intervalSieveData_pureBrunBounds {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (z : ℝ) :
    (intervalSieveData x u).pureBrunBounds z 1 2 := by
  have hω {d : ℕ} (hd : d ≠ 0) : (intervalSieveData x u).omega d = 1 := by
    simp [intervalSieveData,zeta_apply_ne hd]
  refine ⟨?_,?_,?_,?_⟩
  · change ∀ p∈(primeProd z).primeFactors, (p:ℝ) ≤ z
    rw [primeFactors_primeProd]
    exact fun _ hp => (mem_primeFinset_iff.mp hp).2
  · exact fun p hp => (hω (Nat.prime_of_mem_primeFactors hp).ne_zero).le
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [SieveData.density,hω hpr.ne_zero,one_div]
    have h := inv_anti₀ (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hpr.two_le : (2:ℝ) ≤ p)
    linarith
  · intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    rw [SieveData.rem,SieveData.density,hω hpos.ne',one_div,mul_comm ((d:ℝ)⁻¹)]
    exact abs_card_sieveMultiple_Ioc_sub_le_one hx hu hpos

/-- The absolute discrepancy of the rough-number count from its finite
Euler-product approximation is at most 2^π(z), uniformly in the translate. -/
theorem interval_eratosthenes_discrepancy {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (z : ℝ) :
    |(siftedCountOf (Ioc ⌊x⌋₊ ⌊x+u⌋₊) (primeProd z):ℝ) -
      u*(∏ p∈primeFinset z,(1-(p:ℝ)⁻¹))| ≤ (2:ℝ)^(primeFinset z).card := by
  obtain ⟨_,hA,_,hr⟩ := intervalSieveData_pureBrunBounds hx hu z
  have h := eratosthenes_sieve_bound (intervalSieveData x u) z 1 hA hr
  rw [intervalSieveData_eulerProd,one_add_one_eq_two] at h
  change _ ≤ (2:ℝ)^(primeProd z).primeFactors.card at h
  rw [primeFactors_primeProd] at h
  exact h

end AnalyticNumberTheory.SieveMethods
