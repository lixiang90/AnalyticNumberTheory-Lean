import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Removing a logarithmic weight by Abel summation -/

noncomputable section

open MeasureTheory Set

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The Abel transform that recovers an unweighted prime count from its
logarithmically weighted count, based at two. -/
def logarithmicAbelTransform (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F x/Real.log x + ∫ t in (2 : ℝ)..x, F t/(t*(Real.log t)^2)

private theorem continuousOn_logWeight {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => (t*(Real.log t)^2)⁻¹) (uIcc 2 x) := by
  rw [uIcc_of_le hx]
  have hlog : ContinuousOn Real.log (Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono fun t ht => (zero_lt_two.trans_le ht.1).ne'
  exact (continuousOn_id.mul (hlog.pow 2)).inv₀ fun t ht =>
    mul_ne_zero (zero_lt_two.trans_le ht.1).ne' (pow_ne_zero 2 (Real.log_pos (one_lt_two.trans_le ht.1)).ne')

/-- A uniform discrepancy of size E on [2,x] contributes at most E/log 2
after the logarithmic Abel transform. The exact integral of the positive
kernel cancels the dependence on the upper endpoint. -/
theorem abs_logarithmicAbelTransform_sub_le {x E : ℝ} (hx : 2 ≤ x) {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 2 x) (hG : IntervalIntegrable G volume 2 x)
    (H : ∀ t ∈ Icc (2 : ℝ) x, |F t-G t| ≤ E) :
    |logarithmicAbelTransform F x - logarithmicAbelTransform G x| ≤ E/Real.log 2 := by
  let w (t : ℝ) := (t*(Real.log t)^2)⁻¹
  have hw : ContinuousOn w (uIcc 2 x) := continuousOn_logWeight hx
  have hi := (hF.sub hG).mul_continuousOn hw
  have hnorm : |∫ t in (2 : ℝ)..x, (F t-G t)*w t| ≤ ∫ t in (2 : ℝ)..x, E*w t := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => (F t-G t)*w t) hx).trans
    apply intervalIntegral.integral_mono_on hx hi.norm (hw.intervalIntegrable.const_mul E)
    intro t ht
    have ht₀ := zero_lt_two.trans_le ht.1
    have hwt : 0 ≤ w t := by dsimp [w]; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hwt]
    exact mul_le_mul_of_nonneg_right (H t ht) hwt
  have hmass : (∫ t in (2 : ℝ)..x, w t) = (Real.log 2)⁻¹-(Real.log x)⁻¹ := by
    simpa only [w,mul_inv_rev,div_eq_mul_inv,mul_comm] using
      integral_inv_div_log_sq (a:=2) (b:=x) one_lt_two (one_lt_two.trans_le hx)
  rw [intervalIntegral.integral_const_mul,hmass] at hnorm
  have he : logarithmicAbelTransform F x - logarithmicAbelTransform G x =
      (F x-G x)/Real.log x + ∫ t in (2 : ℝ)..x, (F t-G t)*w t := by
    unfold logarithmicAbelTransform
    simp_rw [div_eq_mul_inv,sub_mul,intervalIntegral.integral_sub (hF.mul_continuousOn hw) (hG.mul_continuousOn hw)]
    dsimp only [w]
    ring
  have hxlog : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos hxlog]
  exact (add_le_add (div_le_div_of_nonneg_right (H x ⟨hx,le_rfl⟩) hxlog.le) hnorm).trans_eq (by ring)

/-- For a differentiable main term the Abel transform equals the value at
two divided by log 2, plus the integral of its derivative divided by log t. -/
theorem logarithmicAbelTransform_of_hasDerivAt {x : ℝ} (hx : 2 ≤ x) {F g : ℝ → ℝ}
    (hF : ∀ t ∈ Icc (2 : ℝ) x, HasDerivAt F (g t) t) (hg : ContinuousOn g (Icc 2 x)) :
    logarithmicAbelTransform F x = F 2/Real.log 2 + ∫ t in (2 : ℝ)..x, g t/Real.log t := by
  have hlog : ContinuousOn Real.log (Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono fun t ht => (zero_lt_two.trans_le ht.1).ne'
  have hgI : IntervalIntegrable (fun t => g t/Real.log t) volume 2 x :=
    (hg.div hlog (fun t ht => (Real.log_pos (one_lt_two.trans_le ht.1)).ne')).intervalIntegrable_of_Icc hx
  have hFI : IntervalIntegrable F volume 2 x := (show ContinuousOn F (Icc (2 : ℝ) x) from
    fun t ht => (hF t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hx
  have hwI : IntervalIntegrable (fun t => F t/(t*(Real.log t)^2)) volume 2 x := by
    simpa only [div_eq_mul_inv] using hFI.mul_continuousOn (continuousOn_logWeight hx)
  have hd (t : ℝ) (ht : t ∈ uIcc 2 x) : HasDerivAt (fun u => F u/Real.log u)
      (g t/Real.log t-F t/(t*(Real.log t)^2)) t := by
    rw [uIcc_of_le hx] at ht
    have ht₀ := (zero_lt_two.trans_le ht.1).ne'
    have hl := (Real.log_pos (one_lt_two.trans_le ht.1)).ne'
    convert (hF t ht).div (Real.hasDerivAt_log ht₀) hl using 1
    field_simp [ht₀,hl]
    <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgI.sub hwI)
  rw [intervalIntegral.integral_sub hgI hwI] at h
  unfold logarithmicAbelTransform
  linarith only [h]

end AnalyticNumberTheory.AnalyticTools.Summation
