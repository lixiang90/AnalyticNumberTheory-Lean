import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientEulerProduct

/-! # The singular series for a prime plus a squarefree summand -/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.AdditiveNumberTheory

/-- The signed density for the square-divisor modulus d² at the shift m. -/
def primeSquarefreeCoefficient (m d : ℕ) : ℝ :=
  if d.Coprime m then (μ d : ℝ)*reciprocalTotientCoefficient d else 0

/-- In reduced classes the signed coefficient is μ(d)/φ(d²). -/
theorem primeSquarefreeCoefficient_eq (m d : ℕ) :
    primeSquarefreeCoefficient m d = if d.Coprime m then (μ d : ℝ)/(d^2).totient else 0 := by
  rw [primeSquarefreeCoefficient,reciprocalTotientCoefficient,reciprocalTotientWeight_apply,
    sq,Nat.totient_mul_of_dvd dvd_rfl,Nat.cast_mul]
  by_cases hs : Squarefree d
  · simp only [ite_eq_left hs]
    split <;> ring
  · simp [hs,moebius_eq_zero_of_not_squarefree hs]

/-- The absolute mass is uniformly dominated by the inverse-totient coefficients. -/
theorem abs_primeSquarefreeCoefficient_le (m d : ℕ) :
    |primeSquarefreeCoefficient m d| ≤ reciprocalTotientCoefficient d := by
  by_cases hc : d.Coprime m
  · rw [primeSquarefreeCoefficient,ite_eq_left hc,abs_mul,abs_of_nonneg (reciprocalTotientCoefficient_nonneg d)]
    apply mul_le_of_le_one_left (reciprocalTotientCoefficient_nonneg d)
    exact_mod_cast (abs_moebius_le_one (n := d))
  · simpa only [primeSquarefreeCoefficient,ite_eq_right hc,abs_zero] using reciprocalTotientCoefficient_nonneg d

/-- Absolute convergence of the Möbius series defining the representation density. -/
theorem summable_abs_primeSquarefreeCoefficient (m : ℕ) :
    Summable (fun d => |primeSquarefreeCoefficient m d|) :=
  Summable.of_nonneg_of_le (fun d => abs_nonneg _) (abs_primeSquarefreeCoefficient_le m)
    summable_reciprocalTotientCoefficient

/-- The varying singular series, defined by its absolutely convergent divisor sum. -/
def primeSquarefreeDensity (m : ℕ) : ℝ := ∑' d, primeSquarefreeCoefficient m d

/-- The local factor is one at primes dividing m and 1−1/(p(p−1)) elsewhere. -/
def primeSquarefreeFactor (m : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val ∣ m then 1 else 1-1/((p.val : ℝ)*(p.val-1))

/-- The prime product converges to the divisor-sum density. -/
theorem hasProd_primeSquarefreeDensity (m : ℕ) :
    HasProd (primeSquarefreeFactor m) (primeSquarefreeDensity m) := by
  have h₁ : primeSquarefreeCoefficient m 1 = 1 := by
    simp [primeSquarefreeCoefficient_eq]
  have hm {a b : ℕ} (hab : a.Coprime b) :
      primeSquarefreeCoefficient m (a*b)=primeSquarefreeCoefficient m a*primeSquarefreeCoefficient m b := by
    simp only [primeSquarefreeCoefficient,Nat.coprime_mul_iff_left,
      isMultiplicative_moebius.map_mul_of_coprime hab,Int.cast_mul,reciprocalTotientCoefficient_mul hab]
    split_ifs <;> first | (exfalso; tauto) | ring
  have hp (p : Nat.Primes) :
      (∑' k : ℕ, primeSquarefreeCoefficient m (p.val^k))=primeSquarefreeFactor m p := by
    have hk (k : ℕ) (hk : k ∉ range 2) : primeSquarefreeCoefficient m (p.val^k)=0 := by
      have hk₂ : 2 ≤ k := by simpa only [mem_range,not_lt] using hk
      have hz : μ (p.val^k) = 0 := by
        rw [moebius_apply_prime_pow p.prop (by omega),ite_eq_right (by omega : k ≠ 1)]
      simp only [primeSquarefreeCoefficient_eq,hz,Int.cast_zero,zero_div,ite_self]
    rw [tsum_eq_sum hk,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,h₁,
      primeSquarefreeCoefficient_eq,primeSquarefreeFactor,moebius_apply_prime p.prop,
      Nat.totient_prime_pow_succ p.prop 1,pow_one,Nat.cast_mul,
      Nat.cast_sub p.prop.one_le,Nat.cast_one,Int.cast_neg,Int.cast_one]
    by_cases hd : p.val ∣ m
    · rw [ite_eq_left hd,ite_eq_right (fun hc => p.prop.coprime_iff_not_dvd.mp hc hd),add_zero]
    · rw [ite_eq_right hd,ite_eq_left (p.prop.coprime_iff_not_dvd.mpr hd)]
      ring
  have H := EulerProduct.eulerProduct_hasProd h₁ hm
    (by simpa only [Real.norm_eq_abs] using summable_abs_primeSquarefreeCoefficient m)
    (by simp [primeSquarefreeCoefficient_eq])
  simpa only [hp,primeSquarefreeDensity] using H

/-- The densities stay uniformly away from zero. The reciprocal-totient mass
A gives the explicit lower bound A⁻², independently of the shift. -/
theorem inv_sq_mass_le_primeSquarefreeDensity (m : ℕ) :
    (reciprocalTotientMass^2)⁻¹ ≤ primeSquarefreeDensity m := by
  let A := reciprocalTotientMass
  have hA : 0 < A := zero_lt_one.trans_le one_le_reciprocalTotientMass
  have H := (hasProd_primeSquarefreeDensity m).mul (hasProd_reciprocalTotientMass.mul hasProd_reciprocalTotientMass)
  have hlocal (p : Nat.Primes) : 1 ≤ primeSquarefreeFactor m p*
      ((1+1/((p.val : ℝ)*(p.val-1)))*(1+1/((p.val : ℝ)*(p.val-1)))) := by
    let u := 1/((p.val : ℝ)*(p.val-1))
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    have hden : 2 ≤ (p.val : ℝ)*(p.val-1) := by nlinarith only [hp,sq_nonneg ((p.val : ℝ)-2)]
    have hu : 0 ≤ u := div_nonneg zero_le_one (by linarith)
    have hu' : u ≤ 1/2 := (div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ)<2)).2 (by linarith)
    change 1 ≤ (if p.val ∣ m then 1 else 1-u)*((1+u)*(1+u))
    split
    · nlinarith only [hu,sq_nonneg u]
    · have hs := mul_le_mul_of_nonneg_left hu' hu
      have ht := mul_le_mul_of_nonneg_left hs hu
      nlinarith only [hu,hs,ht]
  have ht : 1 ≤ primeSquarefreeDensity m*(A*A) :=
    ge_of_tendsto' H (fun s => Finset.one_le_prod₀ (fun p _ => hlocal p))
  rw [← one_div,div_le_iff₀ (sq_pos_of_pos hA)]
  simpa only [sq,A] using ht

end AnalyticNumberTheory.AdditiveNumberTheory
