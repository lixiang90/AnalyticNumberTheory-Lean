import AnalyticNumberTheory.AnalyticTools.Gamma.Basic
import AnalyticNumberTheory.AnalyticTools.MellinHankelIntegral
import AnalyticNumberTheory.AnalyticTools.Transforms

/-! # Hankel's integral representation of the reciprocal Gamma function -/

noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The normalized Hankel contour with circle radius exp X and continuously
lifted argument, using the Mellin weight 1-s. -/
def reciprocalGammaHankel (X : ℝ) (s : ℂ) : ℂ :=
  mellinHankelIntegral (fun w => exp (-w)) X (1-s)

/-- The normalized contour is entire in s for each fixed logarithmic radius. -/
theorem differentiable_reciprocalGammaHankel (X : ℝ) :
    Differentiable ℂ (reciprocalGammaHankel X) := by
  have hdec : (fun t : ℝ => exp (-(t:ℂ))) =O[atTop] fun t => Real.exp (-(1:ℝ)*t) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [norm_exp, neg_re, ofReal_re, neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      one_mul]
  have hd := differentiable_mellinHankelIntegral (K := fun w => exp (-w)) (X := X) zero_lt_one
    (fun _ _ => by fun_prop) (by fun_prop) hdec
  exact hd.comp (show Differentiable ℂ (fun s : ℂ => 1 - s) by fun_prop)

/-- On the initial half-plane shrinking the circle leaves a sine jump
times the ordinary Gamma integral. -/
theorem reciprocalGammaHankel_eq_sine_mul_gamma (X : ℝ) {s : ℂ} (hs : s.re < 1) :
    reciprocalGammaHankel X s =
      sin (Real.pi * (1-s)) / (Real.pi:ℂ) * Complex.Gamma (1-s) := by
  have ht : 0 < (1-s).re := by rwa [sub_re, one_re, sub_pos]
  have he : (fun t : ℝ => exp (-(t:ℂ))) = (fun t : ℝ => (Real.exp (-t):ℂ)) := by
    funext t
    rw [ofReal_exp, ofReal_neg]
  have hi : MellinConvergent (fun t : ℝ => exp (-(t:ℂ))) (1-s) := by
    rw [he]
    simpa only [neg_one_mul] using mellinConvergent_exp_neg_mul zero_lt_one ht
  have hb (w : ℂ) (_ : 0 < ‖w‖) (hw : ‖w‖ ≤ Real.exp X) :
      ‖exp (-w)‖ ≤ Real.exp (Real.exp X) := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (by rwa [norm_neg]))
  unfold reciprocalGammaHankel
  rw [mellinHankelIntegral_eq_sine_mul_mellin ht (fun _ _ _ => by fun_prop) hb hi,
    he, mellin_exp_neg ht]

/-- The reflection identity in reciprocal form, valid even at integers. -/
theorem reciprocal_gamma_reflection (s : ℂ) :
    (Complex.Gamma s)⁻¹ * (Complex.Gamma (1-s))⁻¹ = sin (Real.pi*s) / (Real.pi:ℂ) := by
  rw [← mul_inv, gamma_mul_gamma_one_sub, inv_div]

/-- Hankel's formula on the half-plane where the circle can be shrunk. -/
theorem reciprocalGammaHankel_eq_inv_of_re_lt_one (X : ℝ) {s : ℂ} (hs : s.re < 1) :
    reciprocalGammaHankel X s = (Complex.Gamma s)⁻¹ := by
  have ht : 0 < (1-s).re := by rwa [sub_re, one_re, sub_pos]
  rw [reciprocalGammaHankel_eq_sine_mul_gamma X hs, ← reciprocal_gamma_reflection,
    sub_sub_cancel, mul_right_comm, inv_mul_cancel₀ (gamma_ne_zero_of_re_pos ht), one_mul]

/-- Hankel's formula for every complex parameter, by analytic continuation. -/
theorem reciprocalGammaHankel_eq_inv (X : ℝ) (s : ℂ) :
    reciprocalGammaHankel X s = (Complex.Gamma s)⁻¹ := by
  have hd := (differentiable_reciprocalGammaHankel X).differentiableOn.analyticOnNhd isOpen_univ
  have he : reciprocalGammaHankel X = fun w => (Complex.Gamma w)⁻¹ := by
    apply hd.eq_of_eventuallyEq analyticOnNhd_one_div_gamma (z₀ := (0:ℂ))
    filter_upwards [(isOpen_lt continuous_re (continuous_const (y := (1:ℝ)))).mem_nhds
      (show (0:ℂ).re < 1 by norm_num)] with w hw
    exact reciprocalGammaHankel_eq_inv_of_re_lt_one X hw
  exact congrFun he s

/-- The integral is independent of the circle radius. -/
theorem reciprocalGammaHankel_radius_independent (X Y : ℝ) :
    reciprocalGammaHankel X = reciprocalGammaHankel Y :=
  funext fun s => by rw [reciprocalGammaHankel_eq_inv, reciprocalGammaHankel_eq_inv]

end AnalyticNumberTheory.AnalyticTools.Gamma
