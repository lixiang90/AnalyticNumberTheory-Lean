import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CosineOrder
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # The complex sine as an entire function of order one -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- A horizontal shift by π/2 transfers the bound for cosine to sine. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  simpa [cos_sub_pi_div_two] using norm_cos_le_exp_abs_im (z - Real.pi / 2)

/-- Sine has finite type at exponent one. -/
theorem entireFiniteType_sin : EntireFiniteType sin 1 := by
  refine ⟨differentiable_sin,1,zero_le_one,fun z _ => ?_⟩
  rw [one_mul,Real.rpow_one]
  exact (norm_sin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr (abs_im_le_norm _))

/-- Differentiating sine gives cosine, whose order supplies a matching lower bound. -/
theorem exactOrder_sin : exactOrder sin = 1 := by
  have h := entireFiniteType_sin.entireOrderLe
  have hd := (entireOrderLe_exactOrder (h.hasFiniteOrder zero_le_one)).deriv
    (exactOrder_nonneg _)
  rw [Complex.deriv_sin] at hd
  exact le_antisymm (exactOrder_le zero_le_one h)
    (exactOrder_cos.symm.le.trans (exactOrder_le (exactOrder_nonneg _) hd))

/-- All zeros of sine are simple, including the origin. -/
theorem analyticOrderAt_sin_of_zero {z : ℂ} (hz : sin z = 0) :
    analyticOrderAt sin z = 1 := by
  apply (differentiable_sin.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
  rw [Complex.deriv_sin]
  rcases sin_eq_zero_iff_cos_eq.mp hz with h | h <;> simp [h]

open scoped Classical in
/-- The divisor of sine consists of the simple zeros at integral multiples of π. -/
theorem analyticOrderAt_sin (z : ℂ) :
    analyticOrderAt sin z = if ∃ k : ℤ, z = k * (Real.pi:ℂ) then 1 else 0 := by
  split
  · next h => exact analyticOrderAt_sin_of_zero (Complex.sin_eq_zero_iff.mpr h)
  · next h =>
    exact (differentiable_sin.analyticAt z).analyticOrderAt_eq_zero.mpr
      (mt Complex.sin_eq_zero_iff.mp h)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
