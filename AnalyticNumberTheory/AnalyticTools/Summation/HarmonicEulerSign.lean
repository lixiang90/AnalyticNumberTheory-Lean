import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliRecursion
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliFourier
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerTail

/-! # Strict sign of the remainder in the harmonic expansion -/

noncomputable section
open MeasureTheory Set
open scoped Nat
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Over the first complete period, replacing the denominator by its maximum
gives a positive lower bound for the signed tail. -/
theorem harmonicEulerDensity_tail_lower {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ((2*m)! : ℝ) * ((-1:ℝ)^(m+1) * bernoulliKernel (2*m) 0) / (x+1)^(2*m+1) ≤
      (-1:ℝ)^(m+1) * ∫ t in Ioi x, harmonicEulerDensity m t := by
  let B := bernoulliKernel (2*m)
  let A := fun t => (-1:ℝ)^(m+1) * (B 0 - B t)
  let D := fun t => (-1:ℝ)^(m+1) * harmonicEulerDensity m t
  have hA : ∀ t, 0 ≤ A t := bernoulliKernel_even_sub_nonneg hm
  have hB : Continuous B := continuous_bernoulliKernel (by omega)
  have hAC : Continuous A := continuous_const.mul (continuous_const.sub hB)
  have hD (t : ℝ) : D t = ((2*m)! : ℝ) * A t / t^(2*m+1) := by
    dsimp only [D, A, B, harmonicEulerDensity]
    ring
  have hi : IntegrableOn D (Ioi x) := (harmonicEulerDensity_tail hm hx).1.const_mul _
  have hn (t : ℝ) (ht : t ∈ Ioi x) : 0 ≤ D t := by
    rw [hD]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA t)) (pow_nonneg (hx.trans ht).le _)
  have ha : (∫ t in x..x+1, A t) = (-1:ℝ)^(m+1) * B 0 := by
    have h : (∫ t in x..x+1, B t) = 0 := integral_bernoulliKernel_period (by omega) x
    unfold A
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      (hB.intervalIntegrable _ _), h, intervalIntegral.integral_const]
    simp
  have hx₁ : x ≤ x+1 := by linarith
  rw [← integral_const_mul]
  calc
    _ = ∫ t in x..x+1, ((2*m)! : ℝ) * A t / (x+1)^(2*m+1) := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,ha]
    _ ≤ ∫ t in Ioc x (x+1), D t := by
      rw [intervalIntegral.integral_of_le hx₁]
      refine setIntegral_mono_on
        (((continuous_const.mul hAC).div_const _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
      intro t ht
      rw [hD]
      exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hA t))
        (pow_pos (hx.trans ht.1) _) (pow_le_pow_left₀ (hx.trans ht.1).le ht.2 _)
    _ ≤ ∫ t in Ioi x, D t := setIntegral_mono_set hi
      ((ae_restrict_mem measurableSet_Ioi).mono hn) (ae_of_all _ fun _ ht => ht.1)

/-- The tail integral never vanishes, and its sign is that of the even
Bernoulli number of degree 2m. -/
theorem harmonicEulerDensity_tail_sign {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < (-1:ℝ)^(m+1) * ∫ t in Ioi x, harmonicEulerDensity m t :=
  lt_of_lt_of_le (div_pos (mul_pos (by positivity) (bernoulliKernel_even_sign hm))
    (by positivity)) (harmonicEulerDensity_tail_lower hm hx)

/-- The error after retaining corrections through degree 2m−2 is negative
for odd m and positive for even m. -/
theorem harmonic_euler_remainder_sign {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    0 < (-1:ℝ)^m * ((harmonic N:ℝ) - Real.log N - Real.eulerMascheroniConstant -
      harmonicEulerCorrection m N) := by
  rw [harmonic_euler_expansion hN hm]
  convert harmonicEulerDensity_tail_sign hm (by exact_mod_cast hN : 0 < (N:ℝ)) using 1
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
