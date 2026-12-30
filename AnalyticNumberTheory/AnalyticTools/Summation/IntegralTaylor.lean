import AnalyticNumberTheory.AnalyticTools.Summation.WeightedIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Recovering a function and its slope from neighboring integrals -/

noncomputable section
open MeasureTheory Set Complex
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A quadratic integral remainder, oriented from x to y. -/
def integralTaylorRemainder (g : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ t in x..y, ((y:ℂ) - t)^2 / 2 * g t

/-- Integrate Taylor's formula to first order. The identity holds also
when integrating backwards, without a change of convention. -/
theorem integral_taylor_linear {f g h : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (x y : ℝ) :
    (∫ t in x..y, f t) = ((y:ℂ)-x)*f x + ((y:ℂ)-x)^2/2*g x + integralTaylorRemainder h x y := by
  let p := fun t : ℝ => (y:ℂ)-t
  have hp (t : ℝ) : HasDerivAt p (-1) t := by
    simpa [p] using ((hasDerivAt_id' t).ofReal_comp.const_sub (y:ℂ))
  have hq (t : ℝ) : HasDerivAt (fun t => (p t)^2 / 2) (-p t) t := by
    convert ((hp t).pow 2).div_const (2:ℂ) using 1
    norm_num
    ring
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun _ => (-1:ℂ)) (fun t _ => hp t) (fun t _ => hf t)
    intervalIntegrable_const (hgc.intervalIntegrable x y)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun t => -p t) (fun t _ => hq t) (fun t _ => hg t)
    (hpc.neg.intervalIntegrable x y) (hc.intervalIntegrable x y)
  simp only [p,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul,
    neg_mul,one_mul,intervalIntegral.integral_neg] at h₁ h₂
  unfold integralTaylorRemainder
  rw [h₂,h₁]
  ring

/-- On intervals of length at most one the absolute integral of the
second derivative controls the remainder in either orientation. -/
theorem norm_integralTaylorRemainder_le {g : ℝ → ℂ} (hi : Integrable g)
    {x y : ℝ} (hxy : |y-x| ≤ 1) :
    ‖integralTaylorRemainder g x y‖ ≤ |∫ t in x..y, ‖g t‖| := by
  apply intervalIntegral.norm_integral_le_abs_of_norm_le _ hi.norm.intervalIntegrable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have h : |y-t| ≤ 1 := by
    have ht' := uIoc_subset_uIcc ht
    have h₁ := abs_le.mp hxy
    rw [mem_uIcc] at ht'
    rcases ht' with ht' | ht' <;> rw [abs_le] <;> constructor <;> linarith
  rw [norm_mul, norm_div, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, norm_ofNat]
  exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [abs_nonneg (y-t)])

end AnalyticNumberTheory.AnalyticTools.Summation
