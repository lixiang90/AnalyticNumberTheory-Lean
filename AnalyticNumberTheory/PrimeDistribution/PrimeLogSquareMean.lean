import AnalyticNumberTheory.PrimeDistribution.UniformThetaRemainder
import AnalyticNumberTheory.AnalyticTools.Summation.Abel

/-! # The diagonal sum of squared prime logarithms -/

noncomputable section

open Finset MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.PrimeDistribution

/-- The contribution of equal primes in a second moment with logarithmic weights. -/
def primeLogSquareSum (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p)^2

/-- Exact Abel summation expresses the diagonal sum using θ and its integral. -/
theorem primeLogSquareSum_eq_abel {x : ℝ} (hx : 1 ≤ x) :
    primeLogSquareSum x = Chebyshev.theta x*Real.log x-∫ t in (1 : ℝ)..x, Chebyshev.theta t*t⁻¹ := by
  let c (n : ℕ) := if n.Prime then Real.log n else 0
  have hs (t : ℝ) : (∑ n ∈ Icc 1 ⌊t⌋₊, c n) = Chebyshev.theta t := by
    rw [theta_eq_sum_Icc,sum_filter]
  have hd (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) x) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (zero_lt_one.trans_le ht.1).ne'
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 x) :=
    continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans_le ht.1).ne')
  have H := abel_summation_Icc_one_hasDerivAt c hx hd hi
  simp only [hs] at H
  rw [←H,primeLogSquareSum,Nat.primesLE_eq_filter_Icc_one,sum_filter]
  exact sum_congr rfl fun p _ => by dsimp only [c]; split <;> simp [sq]

/-- A common bound E for the θ remainder at every partial endpoint gives the
two leading terms x log x − x, with error at most 1 + 2 E log x. -/
theorem abs_primeLogSquareSum_sub_main_le {x E : ℝ} (hx : 1 ≤ x)
    (H : ∀ t ∈ Set.Icc (1 : ℝ) x, |Chebyshev.theta t-t| ≤ E) :
    |primeLogSquareSum x-(x*Real.log x-x)| ≤ 1+2*E*Real.log x := by
  let R (t : ℝ) := (Chebyshev.theta t-t)*t⁻¹
  have hx₀ := zero_lt_one.trans_le hx
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    exact continuousOn_id.inv₀ fun t ht => (zero_lt_one.trans_le ht.1).ne'
  have hθ : IntervalIntegrable Chebyshev.theta volume 1 x := (Chebyshev.theta_mono.monotoneOn _).intervalIntegrable
  have hr : IntervalIntegrable R volume 1 x := (hθ.sub (continuous_id.intervalIntegrable 1 x)).mul_continuousOn hi
  have heq (t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) x) : Chebyshev.theta t*t⁻¹ = R t+1 := by
    rw [Set.uIcc_of_le hx] at ht
    dsimp [R]
    field_simp [(zero_lt_one.trans_le ht.1).ne']
    ring
  have hI : (∫ t in (1 : ℝ)..x, Chebyshev.theta t*t⁻¹) = (∫ t in (1 : ℝ)..x, R t)+(x-1) := by
    rw [intervalIntegral.integral_congr heq,intervalIntegral.integral_add hr intervalIntegrable_const]
    simp
  have hnorm : |∫ t in (1 : ℝ)..x, R t| ≤ E*Real.log x := by
    have hu : (∫ t in (1 : ℝ)..x, |R t|) ≤ ∫ t in (1 : ℝ)..x, E*t⁻¹ := by
      apply intervalIntegral.integral_mono_on hx hr.abs (hi.intervalIntegrable.const_mul E)
      intro t ht
      dsimp only [R]
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht.1))]
      exact mul_le_mul_of_nonneg_right (H t ht) (inv_nonneg.mpr (zero_le_one.trans ht.1))
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one hx₀,div_one] at hu
    exact (intervalIntegral.abs_integral_le_integral_abs hx).trans hu
  have hxE := H x ⟨hx,le_rfl⟩
  have he : primeLogSquareSum x-(x*Real.log x-x) =
      ((Chebyshev.theta x-x)*Real.log x-(∫ t in (1 : ℝ)..x, R t))+1 := by
    rw [primeLogSquareSum_eq_abel hx,hI]
    ring
  rw [he]
  have hprod : |(Chebyshev.theta x-x)*Real.log x| ≤ E*Real.log x := by
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg hx)]
    exact mul_le_mul_of_nonneg_right hxE (Real.log_nonneg hx)
  have hs := (abs_sub ((Chebyshev.theta x-x)*Real.log x) (∫ t in (1 : ℝ)..x, R t)).trans (add_le_add hprod hnorm)
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hs])

/-- The squared prime logarithms have mean x log x − x with any prescribed
negative logarithmic power in the remainder, uniformly for x ≥ 3. -/
theorem primeLogSquareSum_asymptotic (A : ℝ) :
    ∃ C > 0, ∀ {x : ℝ}, 3 ≤ x → |primeLogSquareSum x-(x*Real.log x-x)| ≤ C*x/(Real.log x)^A := by
  obtain ⟨B,hB,HB⟩ := theta_remainder_add_log_uniform (A+1)
  refine ⟨3*B,by positivity,?_⟩
  intro x hx
  let L := Real.log x
  let E := B*x/L^(A+1)
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx₀).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL₀ := zero_lt_one.trans_le hL
  have hfull (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) x) : |Chebyshev.theta t-t|+L+1 ≤ E := HB hx ht.1 ht.2
  have hE : 1 ≤ E := by linarith only [hfull x ⟨by linarith,le_rfl⟩,abs_nonneg (Chebyshev.theta x-x),hL]
  have hs := abs_primeLogSquareSum_sub_main_le (by linarith : 1 ≤ x)
    (E:=E) (fun t ht => by linarith only [hfull t ht,hL])
  have he : E*L = B*x/L^A := by
    dsimp only [E]
    rw [Real.rpow_add hL₀,Real.rpow_one]
    field_simp
  have hEL : 1 ≤ E*L := one_le_mul_of_one_le_of_one_le hE hL
  change |primeLogSquareSum x-(x*L-x)| ≤ 3*B*x/L^A
  change |primeLogSquareSum x-(x*L-x)| ≤ 1+2*E*L at hs
  calc
    _ ≤ 1+2*E*L := hs
    _ ≤ 3*(E*L) := by linarith only [hEL]
    _ = _ := by rw [he]; ring

end AnalyticNumberTheory.PrimeDistribution
