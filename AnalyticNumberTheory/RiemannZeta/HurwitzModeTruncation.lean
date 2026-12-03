import AnalyticNumberTheory.RiemannZeta.HurwitzFourierTails

/-! # Truncation of Fourier–Mellin integrals in the critical strip -/

noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- One integration by parts bounds the tail at either sign of the frequency
and at every height of the Mellin parameter. -/
theorem norm_hurwitzTail_le_of_parts {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1)
    {ω x : ℝ} (hω : ω≠0) (hx : 0<x) :
    ‖hurwitzTail s ω x‖ ≤ x^(-s.re)*(1+‖s‖/s.re)/|ω| := by
  have he : -(s+1).re= -s.re-1 := by simp;ring
  have htail : ‖∫ u in Ioi x,hurwitzMode (s+1) ω u‖≤x^(-s.re)/s.re := by
    apply (norm_integral_le_integral_norm _).trans
    have h := setIntegral_congr_fun (μ:=volume) measurableSet_Ioi fun u (hu : u∈Ioi x) =>
      norm_hurwitzMode (s+1) ω (hx.trans hu)
    rw [h,he,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hx]
    simp
  rw [hurwitzTail_eq h₀ h₁ hω hx,norm_div]
  simp only [hurwitzFrequency,norm_mul,norm_neg,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg ω)
  apply (norm_sub_le ..).trans
  rw [norm_hurwitzMode _ _ hx,norm_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (norm_nonneg s))).trans_eq
  ring

/-- The Mellin tail vanishes as the finite upper endpoint tends to infinity. -/
theorem tendsto_hurwitzTail_zero {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1)
    {ω : ℝ} (hω : ω≠0) : Tendsto (hurwitzTail s ω) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using norm_hurwitzTail_le_of_parts h₀ h₁ hω hx
  · simpa using ((tendsto_rpow_neg_atTop h₀).mul_const (1+‖s‖/s.re)).div_const |ω|

/-- Fourier–Mellin transform of a complex power, as an ordinary improper
integral from zero (with the sign of ω retained in the gamma multiplier). -/
theorem tendsto_hurwitzMode_halfLine {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) {ω : ℝ} (hω : ω≠0) :
    Tendsto (fun x : ℝ => ∫ u in 0..x,hurwitzMode s ω u) atTop (𝓝 (hurwitzDualMode s ω)) := by
  have H := (tendsto_hurwitzTail_zero h₀ h₁ hω).const_sub (hurwitzDualMode s ω)
  simpa [hurwitzTail] using H

end AnalyticNumberTheory.RiemannZeta
