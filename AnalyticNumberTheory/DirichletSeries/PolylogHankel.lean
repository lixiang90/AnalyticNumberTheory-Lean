import AnalyticNumberTheory.DirichletSeries.PolylogKernel
import AnalyticNumberTheory.AnalyticTools.MellinHankelIntegral

/-! # An entire Hankel interpolation in the polylogarithmic weight -/

noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology Classical
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.DirichletSeries

/-- A logarithmic radius whose closed disk is free of poles of the kernel. -/
def PolylogHankelRadius (z : ℂ) (X : ℝ) : Prop :=
  ∀ w : ℂ,‖w‖≤Real.exp X → 1-z*Complex.exp (-w)≠0

/-- Every point off the cut admits a pole-free circle about the origin. -/
theorem exists_polylogHankelRadius {z : ℂ} (hz : z∈polylogSlitPlane) : ∃ X,PolylogHankelRadius z X := by
  have hn : 1-z≠0 := by
    intro h;have he : z=1 := (sub_eq_zero.mp h).symm;subst z
    simpa [polylogSlitPlane] using hz
  have h₀ : 1-z*Complex.exp (-(0:ℂ))≠0 := by simpa using hn
  have hcont : Continuous (fun w : ℂ => 1-z*Complex.exp (-w)) := by fun_prop
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt.eventually_ne h₀)
  refine ⟨Real.log (r/2),fun w hw => h ?_⟩
  rw [Real.exp_log (by positivity)] at hw
  simpa using (show ‖w‖<r by linarith)

private theorem differentiableAt_kernel_on_disk {z w : ℂ} {X : ℝ} (hX : PolylogHankelRadius z X) (hw : ‖w‖≤Real.exp X) :
    DifferentiableAt ℂ (polylogMellinKernel z) w := by
  have hd := hX w hw
  unfold polylogMellinKernel
  fun_prop (disch := exact hd)

/-- With a fixed admissible radius the normalized contour is entire in s. -/
theorem differentiable_polylogHankel_fixed {z : ℂ} (hz : z∈polylogSlitPlane) {X : ℝ} (hX : PolylogHankelRadius z X) :
    Differentiable ℂ (mellinHankelIntegral (polylogMellinKernel z) X) :=
  differentiable_mellinHankelIntegral zero_lt_one
    (fun _ hw => (differentiableAt_kernel_on_disk hX hw.le).continuousAt)
    (fun t ht => ((differentiableAt_polylogMellinKernel_real hz ((Real.exp_pos X).le.trans ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt)
    (polylogMellinKernel_isBigO_atTop hz)

/-- Shrinking an admissible polylogarithm contour gives the sine factor
times the positive-ray Mellin transform at every weight of positive real part. -/
theorem polylogHankel_fixed_eq_mellin {z : ℂ} (hz : z∈polylogSlitPlane) {X : ℝ} (hX : PolylogHankelRadius z X)
    {s : ℂ} (hs : 0<s.re) : mellinHankelIntegral (polylogMellinKernel z) X s=
      Complex.sin ((π:ℂ)*s)/(π:ℂ)*mellin (fun t : ℝ => polylogMellinKernel z t) s := by
  have hc : ContinuousOn (polylogMellinKernel z) (Metric.closedBall 0 (Real.exp X)) := by
    intro w hw;exact (differentiableAt_kernel_on_disk hX (by simpa using hw)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (Real.exp X)).exists_bound_of_continuousOn hc
  exact mellinHankelIntegral_eq_sine_mul_mellin hs (fun w _ hw => differentiableAt_kernel_on_disk hX hw)
    (fun w _ hw => hC w (by simpa using hw)) (polylogMellinKernel_properties hz hs).1

/-- Any two admissible logarithmic radii give the same entire function. -/
theorem polylogHankel_radius_independent {z : ℂ} (hz : z∈polylogSlitPlane) {X Y : ℝ}
    (hX : PolylogHankelRadius z X) (hY : PolylogHankelRadius z Y) :
    mellinHankelIntegral (polylogMellinKernel z) X=mellinHankelIntegral (polylogMellinKernel z) Y := by
  apply ((differentiable_polylogHankel_fixed hz hX).differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((differentiable_polylogHankel_fixed hz hY).differentiableOn.analyticOnNhd isOpen_univ) (z₀:=(1:ℂ))
  filter_upwards [(isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_re).mem_nhds
    (show 0<(1:ℂ).re by norm_num)] with s hs
  rw [polylogHankel_fixed_eq_mellin hz hX hs,polylogHankel_fixed_eq_mellin hz hY hs]

/-- The normalized Hankel integral of the polylogarithm, independent of its
small circle, as a function of the weight and of the slit-plane parameter. -/
def polylogHankel (s z : ℂ) : ℂ :=
  if h : z∈polylogSlitPlane then mellinHankelIntegral (polylogMellinKernel z)
    (Classical.choose (exists_polylogHankelRadius h)) s else 0

/-- Identification with any admissible concrete contour. -/
theorem polylogHankel_eq_of_radius {z : ℂ} (hz : z∈polylogSlitPlane) {X : ℝ} (hX : PolylogHankelRadius z X) (s : ℂ) :
    polylogHankel s z=mellinHankelIntegral (polylogMellinKernel z) X s := by
  rw [polylogHankel,dite_eq_left hz]
  exact congrFun (polylogHankel_radius_independent hz (Classical.choose_spec (exists_polylogHankelRadius hz)) hX) s

/-- Every admissible spatial parameter yields an entire function of the weight. -/
theorem differentiable_polylogHankel_weight {z : ℂ} (hz : z∈polylogSlitPlane) :
    Differentiable ℂ (fun s => polylogHankel s z) := by
  obtain ⟨X,hX⟩ := exists_polylogHankelRadius hz
  simp_rw [polylogHankel_eq_of_radius hz hX]
  exact differentiable_polylogHankel_fixed hz hX

end AnalyticNumberTheory.DirichletSeries
