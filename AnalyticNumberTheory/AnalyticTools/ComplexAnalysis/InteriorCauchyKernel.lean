import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CauchyMeanCoefficients

/-! # A circular mean kernel for derivatives at arbitrary interior points -/

noncomputable section
open Metric Complex Set
open scoped ComplexConjugate
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The Cauchy kernel expressed against normalized angular measure. -/
def interiorCauchyKernel (k : ℕ) (c w z : ℂ) : ℂ := (z-c)/(z-w)^(k+1)

variable {c w : ℂ} {R r : ℝ}

/-- Off-center Cauchy formula with the normalized circular mean. -/
theorem circleAverage_interiorCauchyKernel_mul {f : ℂ → ℂ} (k : ℕ) (hw : w ∈ ball c R)
    (hf : DiffContOnCl ℂ f (ball c R)) :
    Real.circleAverage (fun z => interiorCauchyKernel k c w z * f z) c R =
      iteratedDeriv k f w / (k.factorial:ℂ) := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hw)
  rw [Real.circleAverage_eq_circleIntegral hR.ne']
  have he : EqOn (fun z => (z-c)⁻¹ • (interiorCauchyKernel k c w z * f z))
      (fun z => (1/(z-w)^(k+1)) • f z) (sphere c R) := by
    intro z hz
    have hzc := sub_ne_zero.mpr (ne_of_mem_sphere hz hR.ne')
    simp only [interiorCauchyKernel, smul_eq_mul, div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hzc]
  rw [circleIntegral.integral_congr hR.le he, hf.circleIntegral_one_div_sub_pow_smul k hw,
    smul_eq_mul, smul_eq_mul]
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [I_ne_zero]

/-- The kernel is continuous along the circle, since its pole lies strictly inside. -/
theorem continuousOn_interiorCauchyKernel (k : ℕ) (hw : w ∈ ball c R) :
    ContinuousOn (interiorCauchyKernel k c w) (sphere c R) := by
  have h₁ : Continuous (fun z : ℂ => z-c) := continuous_id.sub continuous_const
  have h₂ : Continuous (fun z : ℂ => (z-w)^(k+1)) := (continuous_id.sub continuous_const).pow _
  refine h₁.continuousOn.div h₂.continuousOn ?_
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (fun he =>
    (mem_ball.mp hw).ne (show dist w c = R by rw [← he, mem_sphere.mp hz])))

/-- Pointwise majorant on the boundary, uniform in the smaller closed disk. -/
theorem norm_interiorCauchyKernel_le (k : ℕ) (hr : 0 ≤ r) (hrR : r < R)
    (hw : w ∈ closedBall c r) {z : ℂ} (hz : z ∈ sphere c R) :
    ‖interiorCauchyKernel k c w z‖ ≤ R/(R-r)^(k+1) := by
  have hd : R-r ≤ ‖z-w‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z w c, mem_closedBall.mp hw, mem_sphere.mp hz]
  rw [interiorCauchyKernel, norm_div, norm_pow, mem_sphere_iff_norm.mp hz]
  exact div_le_div_of_nonneg_left (hr.trans hrR.le) (pow_pos (sub_pos.mpr hrR) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr hrR.le) hd _)

/-- The denominator from conjugating the angular kernel on the boundary
has no zero anywhere in the closed disk. -/
theorem reflectedCauchyDenominator_ne_zero (hw : w ∈ ball c R)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    (R:ℂ)^2 - conj (w-c)*(z-c) ≠ 0 := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hw)
  have hw' := mem_ball_iff_norm.mp hw
  have hz' := mem_closedBall_iff_norm.mp hz
  apply sub_ne_zero.mpr
  refine ne_of_apply_ne norm (ne_of_gt ?_)
  rw [norm_mul, norm_conj, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr, sq]
  exact (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hw' hr)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
