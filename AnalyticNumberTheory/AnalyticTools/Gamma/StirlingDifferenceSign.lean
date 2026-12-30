import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingDifference
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliFourier
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliRecursion

/-! # Strict sign of the even Bernoulli difference integral on the positive ray -/

noncomputable section
open Complex MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Real integral for the remainder with the constant term included in the kernel. -/
def stirlingDifferenceReal (j p : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), (bernoulliKernel j 0 - bernoulliKernel j t) / (t+x)^(p+1)

/-- The integral on the real ray agrees with the complex definition. -/
theorem stirlingDifference_ofReal (j p : ℕ) (x : ℝ) :
    stirlingDifference j p x = (stirlingDifferenceReal j p x : ℂ) := by
  rw [stirlingDifference, stirlingDifferenceReal, ← integral_complex_ofReal]
  simp only [ofReal_div, ofReal_pow, ofReal_add]

/-- Integrability of the real difference kernel at every positive real argument. -/
theorem integrableOn_stirlingDifferenceReal (j : ℕ) {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (bernoulliKernel j 0 - bernoulliKernel j t) /
      (t+x)^(p+1)) (Ioi 0) := by
  have h := integrableOn_stirlingDifference j hp (ofReal_mem_slitPlane.mpr hx)
  simp only [← ofReal_add, ← ofReal_pow, ← ofReal_div] at h
  exact h.re

/-- Restricting to the first period gives a positive lower bound after removing
the alternating sign. It works for every positive denominator index p. -/
theorem stirlingDifferenceReal_lower {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    (-1:ℝ)^(m+1) * bernoulliKernel (2*m) 0 / (1+x)^(p+1) ≤
      (-1:ℝ)^(m+1) * stirlingDifferenceReal (2*m) p x := by
  let B := bernoulliKernel (2*m)
  let A := fun t => (-1:ℝ)^(m+1) * (B 0 - B t)
  let D := fun t => A t / (t+x)^(p+1)
  have hA : ∀ t, 0 ≤ A t := bernoulliKernel_even_sub_nonneg hm
  have hB : Continuous B := continuous_bernoulliKernel (by omega)
  have hc : Continuous A := continuous_const.mul (continuous_const.sub hB)
  have hi : IntegrableOn D (Ioi 0) := by
    simpa only [D, A, B, IntegrableOn, mul_div_assoc] using
      (integrableOn_stirlingDifferenceReal (2*m) hp hx).const_mul ((-1:ℝ)^(m+1))
  have hn (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 ≤ D t :=
    div_nonneg (hA t) (pow_nonneg (add_pos ht hx).le _)
  have ha : (∫ t in (0:ℝ)..1, A t) = (-1:ℝ)^(m+1) * B 0 := by
    have h : (∫ t in (0:ℝ)..1, B t) = 0 := by
      simpa using (integral_bernoulliKernel_period (j := 2*m) (by omega) 0)
    unfold A
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      (hB.intervalIntegrable _ _), h, intervalIntegral.integral_const]
    simp
  have he : (-1:ℝ)^(m+1) * stirlingDifferenceReal (2*m) p x =
      ∫ t in Ioi (0:ℝ), D t := by
    simp only [stirlingDifferenceReal, D, A, B, mul_div_assoc, integral_const_mul]
  rw [he]
  calc
    _ = ∫ t in (0:ℝ)..1, A t / (1+x)^(p+1) := by rw [intervalIntegral.integral_div, ha]
    _ ≤ ∫ t in Ioc (0:ℝ) 1, D t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_on
        ((hc.div_const _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
      intro t ht
      exact div_le_div_of_nonneg_left (hA t) (pow_pos (add_pos ht.1 hx) _)
        (pow_le_pow_left₀ (add_pos ht.1 hx).le (add_le_add_left ht.2 _) _)
    _ ≤ ∫ t in Ioi (0:ℝ), D t := setIntegral_mono_set hi
      ((ae_restrict_mem measurableSet_Ioi).mono hn) (ae_of_all _ fun _ ht => ht.1)

/-- At every positive real argument the even difference integral has the strict
sign of the Bernoulli coefficient of the same order. -/
theorem stirlingDifferenceReal_sign {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    0 < (-1:ℝ)^(m+1) * stirlingDifferenceReal (2*m) p x :=
  lt_of_lt_of_le (div_pos (bernoulliKernel_even_sign hm) (by positivity))
    (stirlingDifferenceReal_lower hm hp hx)

/-- The next difference integral gives the exact gap between this integral
and its first Bernoulli term. -/
theorem stirlingDifferenceReal_step {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    stirlingDifferenceReal (2*m) p x =
      bernoulliKernel (2*m) 0 / ((p:ℝ)*x^p) +
        (p+1:ℝ)*(p+2)*stirlingDifferenceReal (2*(m+1)) (p+2) x := by
  have hs := ofReal_mem_slitPlane.mpr hx
  apply ofReal_injective
  rw [← stirlingDifference_ofReal, stirlingDifference_eq _ hp hs,
    even_stirlingBernoulliIntegral_eq_difference hm hp hs, stirlingDifference_ofReal]
  push_cast
  ring

/-- On the positive real axis the magnitude is strictly less than the leading
integrated constant term. -/
theorem abs_stirlingDifferenceReal_lt {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    |stirlingDifferenceReal (2*m) p x| < |bernoulliKernel (2*m) 0| / ((p:ℝ)*x^p) := by
  have he : ∀ y : ℝ, 0 < (-1:ℝ)^(m+1)*y → |y| = (-1:ℝ)^(m+1)*y := by
    intro y hy
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using abs_of_pos hy
  rw [he _ (stirlingDifferenceReal_sign hm hp hx), he _ (bernoulliKernel_even_sign hm),
    stirlingDifferenceReal_step hm hp hx]
  have hh := stirlingDifferenceReal_sign (Nat.succ_pos m) (Nat.succ_pos (p+1)) hx
  rw [pow_succ (-1:ℝ) (m+1)] at hh
  have h := mul_pos (show 0 < (p+1:ℝ)*(p+2) by positivity) hh
  rw [← sub_pos]
  convert h using 1
  ring

end AnalyticNumberTheory.AnalyticTools.Gamma
