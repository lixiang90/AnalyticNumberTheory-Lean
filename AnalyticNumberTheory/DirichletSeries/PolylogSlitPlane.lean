import AnalyticNumberTheory.DirichletSeries.PolylogContinuation
import AnalyticNumberTheory.DirichletSeries.PolylogHankelParameter
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The polylogarithm and its Euler derivative throughout the slit plane -/

noncomputable section
open Set Complex Real Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

/-- The continued polylogarithm is holomorphic in z off [1,∞) for each s.
Together with the weight theorem this gives both variable-wise continuations. -/
theorem differentiableOn_polylogContinuation_argument (s : ℂ) :
    DifferentiableOn ℂ (polylogContinuation s) polylogSlitPlane := by
  intro z hz
  by_cases hs : 0<s.re
  · rw [show polylogContinuation s=(fun w : ℂ => mellin (fun t : ℝ => polylogMellinKernel w t) s/Complex.Gamma s) from funext (polylogContinuation_eq_mellin hs)]
    exact ((differentiableAt_polylogMellin_argument hs hz).div_const _).differentiableWithinAt
  · have he : polylogContinuation s =ᶠ[𝓝 z] fun y => Complex.Gamma (1-s)*polylogHankel s y :=
      eventually_of_mem (isOpen_polylogSlitPlane.mem_nhds hz) fun y hy => polylogContinuation_eq_hankel hy
        (lt_of_le_of_lt (le_of_not_gt hs) zero_lt_one)
    exact (((differentiableAt_polylogHankel_argument hz s).const_mul _).congr_of_eventuallyEq he).differentiableWithinAt

private theorem at_origin_of_disk {f g : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f polylogSlitPlane)
    (hg : AnalyticOnNhd ℂ g polylogSlitPlane) (h : ∀ w : ℂ,‖w‖<1 → f w=g w) :
    EqOn f g polylogSlitPlane := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_polylogSlitPlane
    (mem_polylogSlitPlane_of_norm_lt_one (by simp : ‖(0:ℂ)‖<1))
  exact eventually_of_mem ((isOpen_lt continuous_norm (continuous_const (y:=(1:ℝ)))).mem_nhds
    (by simp : ‖(0:ℂ)‖<1)) h

/-- The Euler derivative in z lowers s by one on the full slit plane. -/
theorem polylogContinuation_weight_sub_one (s : ℂ) {z : ℂ} (hz : z∈polylogSlitPlane) :
    polylogContinuation (s-1) z=z*deriv (polylogContinuation s) z := by
  have hA (v : ℂ) := (differentiableOn_polylogContinuation_argument v).analyticOnNhd isOpen_polylogSlitPlane
  apply at_origin_of_disk (hA (s-1)) (fun w hw => analyticAt_id.mul ((hA s w hw).deriv)) _ hz
  intro w hw
  have he : polylogContinuation s =ᶠ[𝓝 w] polylogarithm s :=
    eventually_of_mem ((isOpen_lt (continuous_norm (E:=ℂ)) (continuous_const (y:=(1:ℝ)))).mem_nhds (x:=w) hw) fun y hy => polylogContinuation_eq_series hy s
  change polylogContinuation (s-1) w=w*deriv (polylogContinuation s) w
  rw [polylogContinuation_eq_series hw,he.deriv_eq,polylogarithm_weight_sub_one s hw]

/-- At weight zero the global continuation is the rational function z/(1-z). -/
theorem polylogContinuation_zero_weight {z : ℂ} (hz : z∈polylogSlitPlane) : polylogContinuation 0 z=z/(1-z) := by
  apply at_origin_of_disk ((differentiableOn_polylogContinuation_argument 0).analyticOnNhd isOpen_polylogSlitPlane)
    (fun w hw => analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by
      intro he;have h : w=1 := (sub_eq_zero.mp he).symm;subst w;simpa [polylogSlitPlane] using hw)) _ hz
  intro w hw;rw [polylogContinuation_eq_series hw,polylogarithm_zero_weight hw];rfl

/-- At weight one the continued function is minus the principal logarithm of
1-z everywhere on the slit plane. -/
theorem polylogContinuation_one_weight {z : ℂ} (hz : z∈polylogSlitPlane) :
    polylogContinuation 1 z= -Complex.log (1-z) := by
  have hd (w : ℂ) (hw : w∈polylogSlitPlane) : 1-w∈Complex.slitPlane := by
    simpa only [polylogSlitPlane,Set.mem_setOf_eq,Complex.mem_slitPlane_iff,Complex.sub_re,Complex.one_re,sub_pos,Complex.sub_im,
      Complex.one_im,zero_sub,neg_ne_zero] using hw
  apply at_origin_of_disk ((differentiableOn_polylogContinuation_argument 1).analyticOnNhd isOpen_polylogSlitPlane)
    (fun w hw => ((analyticAt_clog (hd w hw)).comp (analyticAt_const.sub analyticAt_id)).neg) _ hz
  intro w hw;rw [polylogContinuation_eq_series hw,polylogarithm_one_weight hw];rfl

/-- The normalized Hankel integral at weight zero is z/(1-z), including
parameters beyond the unit circle. -/
theorem polylogHankel_zero_weight {z : ℂ} (hz : z∈polylogSlitPlane) :
    polylogHankel 0 z=z/(1-z) := by
  rw [polylogHankel_eq_div_gamma hz,polylogContinuation_zero_weight hz,sub_zero,Complex.Gamma_one,div_one]

end AnalyticNumberTheory.DirichletSeries
