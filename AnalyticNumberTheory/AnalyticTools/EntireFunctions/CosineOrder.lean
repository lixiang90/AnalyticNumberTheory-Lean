import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteType
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.PowerSubstitution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Order one for the complex cosine -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- The exponential bound for cosine depends only on the imaginary part. -/
theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  rw [cos, norm_div, norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_two]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_exp, Real.exp_le_exp]
    simpa using neg_le_abs z.im
  · rw [norm_exp, Real.exp_le_exp]
    simpa using le_abs_self z.im

/-- The cosine has finite type at exponent one. -/
theorem entireFiniteType_cos : EntireFiniteType cos 1 := by
  refine ⟨differentiable_cos,1,zero_le_one,fun z _ => ?_⟩
  rw [one_mul,Real.rpow_one]
  exact (norm_cos_le_exp_abs_im z).trans (Real.exp_le_exp.mpr (abs_im_le_norm _))

/-- On the imaginary axis cosine dominates half the real exponential. -/
theorem exp_le_two_mul_norm_cos_mul_I (r : ℝ) :
    Real.exp r ≤ 2 * ‖cos ((r:ℂ)*I)‖ := by
  rw [cos_mul_I, ← ofReal_cosh, norm_real, Real.norm_of_nonneg (Real.cosh_pos r).le,
    Real.cosh_eq]
  linarith [Real.exp_pos (-r)]

/-- Cosine has exact order one. Its growth on the imaginary axis already forces
this lower bound. -/
theorem exactOrder_cos : exactOrder cos = 1 := by
  have ho := entireFiniteType_cos.entireOrderLe
  refine le_antisymm (exactOrder_le zero_le_one ho) ?_
  rw [← exactOrder_cexp]
  apply exactOrder_le (exactOrder_nonneg _)
  refine ⟨differentiable_exp,fun ε hε => ?_⟩
  obtain ⟨C,hC,h⟩ := (entireOrderLe_exactOrder (ho.hasFiniteOrder zero_le_one)).norm_le hε
  refine ⟨2*C,by positivity,fun z => ?_⟩
  rw [norm_exp, mul_assoc]
  refine (Real.exp_le_exp.mpr (re_le_norm z)).trans
    ((exp_le_two_mul_norm_cos_mul_I ‖z‖).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  simpa [norm_mul] using h ((‖z‖:ℂ)*I)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
