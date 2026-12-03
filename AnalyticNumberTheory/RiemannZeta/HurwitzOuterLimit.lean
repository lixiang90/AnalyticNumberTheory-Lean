import AnalyticNumberTheory.RiemannZeta.HurwitzKernelOuterCircles
import AnalyticNumberTheory.RiemannZeta.HurwitzHankel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Vanishing of the outer Hurwitz contour in the left half-plane -/

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

theorem hurwitzOuterRadius_pos (N : ℕ) : 0<hurwitzOuterRadius N := by
  unfold hurwitzOuterRadius;positivity

/-- The odd-pi radii tend to infinity. -/
theorem tendsto_hurwitzOuterRadius : Tendsto hurwitzOuterRadius atTop atTop := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact (tendsto_atTop_add_const_right atTop 1 h).atTop_mul_const Real.pi_pos

/-- The circular part tends to zero along the odd-pi radii whenever Re s < 0. -/
theorem tendsto_hurwitzMellinArc_outer {a : ℝ} (ha : a∈Icc (0:ℝ) 1) {s : ℂ} (hs : s.re<0) :
    Tendsto (fun N => hankelMellinArc (hurwitzMellinKernel a) s (Real.log (hurwitzOuterRadius N)))
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hurwitzMellinKernel_outer_bound
  have hlim : Tendsto (fun N => Real.exp (s.re*Real.log (hurwitzOuterRadius N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hs).mpr
      (Real.tendsto_log_atTop.comp tendsto_hurwitzOuterRadius))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (by simpa using hlim.const_mul (C*Real.exp (2*π*|s.im|)*(2*π)))
  have hb (u : ℂ) (hu : ‖u‖=Real.exp (Real.log (hurwitzOuterRadius N))) :
      ‖u‖^(0:ℝ)*‖hurwitzMellinKernel a u‖≤C := by
    rw [Real.exp_log (hurwitzOuterRadius_pos N)] at hu
    simpa only [Real.rpow_zero,one_mul] using hC ha N hu
  simpa only [sub_zero] using norm_hankelMellinArc_le_of_order (s:=s) hb

/-- Both sides of the ray and the outer circle disappear when the Hankel contour
expands through the odd-pi radii in the left half-plane. -/
theorem tendsto_hurwitzHankel_outer {a : ℝ} (ha : a∈Icc (0:ℝ) 1) {s : ℂ} (hs : s.re<0) :
    Tendsto (fun N => hurwitzHankel a (Real.log (hurwitzOuterRadius N)) s) atTop (𝓝 0) := by
  have htail := tendsto_integral_Ioi_zero (f:=fun t : ℝ => hurwitzMellinKernel a t*(t:ℂ)^(s-1))
    (μ:=volume) tendsto_hurwitzOuterRadius
  simpa only [hurwitzHankel,Real.exp_log (hurwitzOuterRadius_pos _),mul_zero,add_zero]
    using (tendsto_hurwitzMellinArc_outer ha hs).add (htail.const_mul (Complex.exp (s*(2*π*I))-1))

end AnalyticNumberTheory.RiemannZeta
