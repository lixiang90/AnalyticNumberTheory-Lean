import AnalyticNumberTheory.PrimeDistribution.ConductorBlockMeans
import AnalyticNumberTheory.SieveMethods.ReciprocalConductorLargeSieve
import AnalyticNumberTheory.AnalyticTools.Summation.DyadicTails
import AnalyticNumberTheory.DirichletLFunctions.IntervalPerronProducts

/-! # Reciprocal-conductor means of tail polynomials on the line of real part one -/

noncomputable section
open Finset Complex
open scoped Classical
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.DirichletLFunctions
open AnalyticNumberTheory.SieveMethods
namespace AnalyticNumberTheory.PrimeDistribution

/-- The reciprocal-totient large sieve at an arbitrary height on real part
one. Both the interval length and the squared coefficient weights are retained. -/
theorem conductor_interval_polynomial_second_one (a : ℕ → ℂ) (L W R : ℕ) {Q : ℕ}
    (hQ : 1 ≤ Q) {s : ℂ} (hs : s.re=1) :
    conductorBlockMean Q R (fun p => ‖intervalCharacterPolynomial p.2 a L W s‖^2) ≤
      (2*(R : ℝ)+((W-L : ℕ) : ℝ)/Q) * ∑ n ∈ Ioc L W, ‖a n‖^2/(n : ℝ)^2 := by
  by_cases hLW : L ≤ W
  · let b (n : ℕ) := a n*(n : ℂ)^(-s)
    have H := reciprocal_conductor_large_sieve b L (W-L) hQ R
    rw [Nat.add_sub_of_le hLW] at H
    have hpoly {q : ℕ} (χ : DirichletCharacter ℂ q) :
        intervalCharacterPolynomial χ a L W s = ∑ n ∈ Ioc L W, b n*χ n :=
      sum_congr rfl fun n _ => by dsimp only [b]; ring
    have hev (n : ℕ) (hn : n ∈ Ioc L W) : ‖b n‖^2=‖a n‖^2/(n : ℝ)^2 := by
      have hp := (Nat.zero_le L).trans_lt (mem_Ioc.mp hn).1
      simp only [b,norm_mul,mul_pow,Complex.norm_natCast_cpow_of_pos hp,Complex.neg_re,hs,
        Real.rpow_neg_one,inv_pow,div_eq_mul_inv]
    rw [sum_congr rfl hev] at H
    simpa only [conductorBlockMean_eq_sum,hpoly] using H
  · simp [conductorBlockMean_eq_sum,intervalCharacterPolynomial,Ioc_eq_empty_of_le (le_of_not_ge hLW)]

private theorem harmonic_block (a : ℕ → ℂ) {A L W Q R : ℕ} (hA : 1 ≤ A)
    (hAL : A ≤ L) (hW : W-L ≤ L) (hQ : 1 ≤ Q) {s : ℂ} (hs : s.re=1) :
    conductorBlockMean Q R (fun p => ‖intervalCharacterPolynomial p.2 a L W s‖^2) ≤
      (2*(R : ℝ)/A+1/(Q : ℝ)) * ∑ n ∈ Ioc L W, ‖a n‖^2/(n : ℝ) := by
  apply (conductor_interval_polynomial_second_one a L W R hQ hs).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hLn := (mem_Ioc.mp hn).1.le
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le L).trans_lt (mem_Ioc.mp hn).1)
  have hA₀ : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have h₁ : 2*(R : ℝ) ≤ 2*(R : ℝ)/A*n := by
    calc _ = 2*(R : ℝ)/A*A := (div_mul_cancel₀ _ hA₀.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hAL.trans hLn)) (by positivity)
  have h₂ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hW.trans hLn) : ((W-L : ℕ) : ℝ) ≤ n)
    (Nat.cast_nonneg (α:=ℝ) Q)
  have hfactor : 2*(R : ℝ)+((W-L : ℕ) : ℝ)/Q ≤ (2*(R : ℝ)/A+1/(Q : ℝ))*n := by
    rw [add_mul]
    exact add_le_add h₁ (h₂.trans_eq (by ring))
  apply (mul_le_mul_of_nonneg_right hfactor (by positivity : 0 ≤ ‖a n‖^2/(n : ℝ)^2)).trans_eq
  field_simp

/-- Removing the first A coefficients saves A in the conductor term
and Q in the length term. The loss k is the number of dyadic blocks needed
to reach X. The bound is uniform in the ordinate and in both endpoints. -/
theorem conductor_tail_polynomial_second (a : ℕ → ℂ) {Q R A X k : ℕ}
    (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hX : X ≤ 2^k) {s : ℂ} (hs : s.re=1) :
    conductorBlockMean Q R (fun p => ‖intervalCharacterPolynomial p.2 a A X s‖^2) ≤
      (k : ℝ)*(2*(R : ℝ)/A+1/(Q : ℝ)) * ∑ n ∈ Ioc A X, ‖a n‖^2/(n : ℝ) := by
  let L (j : ℕ) := max A (2^j)
  let W (j : ℕ) := min X (2^(j+1))
  let P (j : ℕ) (p : (q : ℕ) × DirichletCharacter ℂ q) :=
    ‖intervalCharacterPolynomial p.2 a (L j) (W j) s‖^2
  have him (p : (q : ℕ) × DirichletCharacter ℂ q) :
      ‖intervalCharacterPolynomial p.2 a A X s‖^2 ≤ (k : ℝ)*∑ j ∈ range k, P j p :=
    norm_sum_Ioc_sq_le_dyadic_tails (fun n : ℕ => a n*p.2 n*(n : ℂ)^(-s)) hA hX
  have hW (j : ℕ) : W j-L j ≤ L j := by
    have hw := min_le_right X (2^(j+1))
    have hl := le_max_right A (2^j)
    rw [pow_succ] at hw
    dsimp only [W,L]; omega
  apply (conductorBlockMean_mono (fun p _ => him p)).trans
  rw [conductorBlockMean_const_mul,conductorBlockMean_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  rw [sum_Ioc_eq_dyadic_tails _ hA hX,mul_sum]
  exact sum_le_sum fun j _ => harmonic_block a hA (le_max_left _ _) (hW j) hQ hs

end AnalyticNumberTheory.PrimeDistribution
