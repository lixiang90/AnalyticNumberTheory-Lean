import AnalyticNumberTheory.PrimeDistribution.UniformThetaRemainder
import AnalyticNumberTheory.AnalyticTools.Summation.Abel

/-! # A linear weight in prime-pair counts -/

noncomputable section

open Finset MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.PrimeDistribution

/-- The sum of log(p) times the positive part of p−h for primes up to x. -/
def primeLinearWeightSum (x h : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p*max ((p : ℝ)-h) 0

/-- Exact Abel summation for a linear weight starting at a real threshold h. -/
theorem primeLinearWeightSum_eq_abel {x h : ℝ} (hh : 0 ≤ h) (hhx : h ≤ x) :
    primeLinearWeightSum x h = Chebyshev.theta x*(x-h)-∫ t in h..x, Chebyshev.theta t := by
  let c (n : ℕ) := if n.Prime then Real.log n else 0
  have hc (t : ℝ) : (∑ n ∈ Icc 1 ⌊t⌋₊, c n)=Chebyshev.theta t := by rw [theta_eq_sum_Icc,sum_filter]
  have hd : deriv (fun t : ℝ => t-h) = fun _ => 1 := funext fun t => ((hasDerivAt_id' t).sub_const h).deriv
  have ha := abel_summation_Ioc_one c (f:=fun t => t-h) hh hhx
    (fun t _ => ((hasDerivAt_id' t).sub_const h).differentiableAt) (by rw [hd]; exact continuousOn_const)
  simp only [hc,hd,mul_one,sub_self,mul_zero,sub_zero] at ha
  rw [←ha,primeLinearWeightSum]
  let P := Nat.primesLE ⌊x⌋₊
  have hset : (P.filter fun p : ℕ => h < (p : ℝ))=(Ioc ⌊h⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [P,mem_filter,Nat.mem_primesLE,mem_Ioc,Nat.floor_lt hh]
    tauto
  calc
    _ = ∑ p ∈ P.filter (fun p : ℕ => h < (p : ℝ)), Real.log p*((p : ℝ)-h) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : h < (p : ℝ)
      · rw [ite_eq_left hp,max_eq_left (sub_nonneg.mpr hp.le)]
      · rw [ite_eq_right hp,max_eq_right (sub_nonpos.mpr (le_of_not_gt hp)),mul_zero]
    _ = _ := by
      rw [hset,sum_filter]
      exact sum_congr rfl fun p _ => by dsimp only [c]; split <;> simp

/-- Uniformly in 1 ≤ h ≤ x the linear weight has main term (x−h)²/2, with
an O_A(x²/(log x)^A) remainder for every fixed logarithmic power. -/
theorem primeLinearWeightSum_asymptotic (A : ℝ) :
    ∃ C > 0, ∀ {x h : ℝ}, 3 ≤ x → 1 ≤ h → h ≤ x →
      |primeLinearWeightSum x h-(x-h)^2/2| ≤ C*x^2/(Real.log x)^A := by
  obtain ⟨B,hB,HB⟩ := theta_remainder_add_log_uniform A
  refine ⟨2*B,by positivity,?_⟩
  intro x h hx hh hhx
  let E := B*x/(Real.log x)^A
  have hx₀ : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have H (t : ℝ) (ht : t ∈ Set.Icc h x) : |Chebyshev.theta t-t| ≤ E := by
    have hv := HB hx (hh.trans ht.1) ht.2
    linarith only [hv,hlog]
  have hi : |∫ t in h..x, (Chebyshev.theta t-t)| ≤ E*(x-h) := by
    have hv := intervalIntegral.norm_integral_le_of_norm_le_const (a:=h) (b:=x)
      (f:=fun t : ℝ => Chebyshev.theta t-t) (C:=E) (fun t ht => by
        rw [Set.uIoc_of_le hhx] at ht
        simpa only [Real.norm_eq_abs] using H t ⟨ht.1.le,ht.2⟩)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hhx)] using hv
  have htheta : IntervalIntegrable Chebyshev.theta volume h x := (Chebyshev.theta_mono.monotoneOn _).intervalIntegrable
  have he : primeLinearWeightSum x h-(x-h)^2/2 =
      (Chebyshev.theta x-x)*(x-h)-∫ t in h..x, (Chebyshev.theta t-t) := by
    rw [primeLinearWeightSum_eq_abel (zero_le_one.trans hh) hhx,
      intervalIntegral.integral_sub (g:=fun t : ℝ => t) htheta (continuous_id.intervalIntegrable h x),integral_id]
    ring
  rw [he]
  have hp : |(Chebyshev.theta x-x)*(x-h)| ≤ E*(x-h) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hhx)]
    exact mul_le_mul_of_nonneg_right (H x ⟨hhx,le_rfl⟩) (sub_nonneg.mpr hhx)
  have hs := (abs_sub ((Chebyshev.theta x-x)*(x-h)) (∫ t in h..x, (Chebyshev.theta t-t))).trans (add_le_add hp hi)
  calc
    _ ≤ E*(x-h)+E*(x-h) := hs
    _ ≤ 2*(E*x) := by linarith only [mul_le_mul_of_nonneg_left (sub_le_self x (zero_le_one.trans hh)) hE]
    _ = _ := by dsimp only [E]; ring

end AnalyticNumberTheory.PrimeDistribution
