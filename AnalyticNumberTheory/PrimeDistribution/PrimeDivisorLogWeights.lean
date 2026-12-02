import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! # Logarithmic weights on the prime divisors of an integer -/

noncomputable section

open Real Finset

namespace AnalyticNumberTheory.PrimeDistribution

/-- The distinct prime divisors have total logarithmic weight at most log q. -/
theorem sum_log_primeFactors_le (q : ℕ) [NeZero q] :
    ∑ p∈q.primeFactors, Real.log p ≤ Real.log q := by
  rw [←Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  have hp : 0<∏ p∈q.primeFactors, (p:ℝ) :=
    prod_pos fun p h => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  apply Real.log_le_log hp
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

/-- Uniform double-logarithmic bound for the reciprocal logarithmic weights
of primes dividing q. The constant is the explicit first Mertens bound. -/
theorem sum_log_div_primeFactors_le_loglog (q : ℕ) [NeZero q] :
    ∑ p∈q.primeFactors, Real.log p/p ≤ Real.log (Real.log ((q:ℝ)+2))+mertensOneBound+1 := by
  classical
  let X := Real.log ((q:ℝ)+2)
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hX : 1≤X := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  have hx := zero_lt_one.trans_le hX
  let F := q.primeFactors
  let f := fun p : ℕ => Real.log p/p
  have hpos (p : ℕ) (hp : p.Prime) : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hsmall : (∑ p∈F.filter (fun n : ℕ => (n:ℝ)≤X), f p)≤Real.log X+mertensOneBound := by
    have hsub : F.filter (fun p : ℕ => (p:ℝ)≤X)⊆Nat.primesLE ⌊X⌋₊ := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor h',Nat.prime_of_mem_primeFactors h⟩
    have he := sum_le_sum_of_subset_of_nonneg (f:=f) hsub
      (fun p hp _ => div_nonneg (hpos p (Nat.prime_of_mem_primesLE hp)) (Nat.cast_nonneg _))
    have h := (abs_le.mp (abs_mertens_one_sub_log_le hX)).2
    dsimp only [f] at he ⊢
    linarith only [h,he]
  have hlarge : (∑ p∈F.filter (fun n : ℕ => ¬(n:ℝ)≤X), f p)≤1 := by
    calc
      _ ≤ ∑ p∈F.filter (fun n : ℕ => ¬(n:ℝ)≤X), Real.log p/X := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h,h'⟩ := mem_filter.mp hp
        exact div_le_div_of_nonneg_left (hpos p (Nat.prime_of_mem_primeFactors h)) hx (le_of_lt (lt_of_not_ge h'))
      _ ≤ (∑ p∈F, Real.log p)/X := by
        rw [←sum_div]
        exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun p hp _ => hpos p (Nat.prime_of_mem_primeFactors hp))) hx.le
      _ ≤ 1 := (div_le_one hx).mpr ((sum_log_primeFactors_le q).trans
        (Real.log_le_log (by linarith : 0<(q:ℝ)) (by linarith)))
  have h := sum_filter_add_sum_filter_not F (fun p : ℕ => (p:ℝ)≤X) f
  change ∑ p∈F, f p ≤ Real.log X+mertensOneBound+1
  linarith only [h,hsmall,hlarge]

/-- The local Euler derivative weights log(p)/(p−1) have the same
double-logarithmic growth, uniformly over all moduli. -/
theorem sum_log_div_prime_sub_one_le_loglog (q : ℕ) [NeZero q] :
    ∑ p∈q.primeFactors, Real.log p/(p-1:ℝ) ≤ 2*(Real.log (Real.log ((q:ℝ)+2))+mertensOneBound+1) := by
  have h := mul_le_mul_of_nonneg_left (sum_log_div_primeFactors_le_loglog q) (by norm_num : (0:ℝ)≤2)
  refine le_trans ?_ h
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h₂ : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg (Real.log_nonneg (by linarith : (1:ℝ)≤p)) (sub_nonneg.mpr h₂)]

end AnalyticNumberTheory.PrimeDistribution
