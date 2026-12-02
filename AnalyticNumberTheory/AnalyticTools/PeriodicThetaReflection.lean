import AnalyticNumberTheory.AnalyticTools.FourierThetaKernels

/-! # Reflection of Gaussian theta moments with periodic weights

Poisson summation at the reciprocal scale replaces the original array
by its positive-frequency discrete Fourier transform. The first moment
has one extra power of the scale and a factor of −i.
-/

noncomputable section

open Finset Complex HurwitzZeta

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- A scalar multiplying all periodic coefficients factors out of the theta moment. -/
theorem periodicTheta_const_mul (c : ℂ) (F : ZMod q → ℂ) (j : ℕ) (x : ℝ) :
    periodicTheta (fun a => c*F a) j x = c * periodicTheta F j x := by
  simp only [periodicTheta, mul_assoc, tsum_mul_left]

/-- The zeroth Gaussian moment at the reciprocal scale involves the positive-frequency Fourier weights. -/
theorem periodicTheta_zero_one_div (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    periodicTheta F 0 (1/x) =
      (Real.sqrt (x/q) : ℂ) * periodicTheta (fun k => ZMod.dft F (-k)) 0 x := by
  have ht : 0 < x/q := div_pos hx (Nat.cast_pos.mpr (NeZero.pos q))
  have hinv : (q : ℝ)*(1/x) = (x/q)⁻¹ := by rw [inv_div]; ring
  have hK (a : ZMod q) : evenKernel (ZMod.toAddCircle a) ((q : ℝ)*(1/x)) =
      Real.sqrt (x/q)*cosKernel (ZMod.toAddCircle a) (x/q) := by
    rw [evenKernel_functional_equation, hinv, Real.inv_rpow ht.le]
    simp only [Real.sqrt_eq_rpow, one_div, inv_inv]
  rw [periodicTheta_zero_eq_evenKernel F (one_div_pos.mpr hx), ← sum_cosKernel_eq_fourierTheta F hx,
    mul_sum]
  apply sum_congr rfl
  intro a _
  rw [hK, Complex.ofReal_mul]
  ring

/-- Reciprocal-scale reflection of the first moment has scalar −ix times the zeroth-moment factor. -/
theorem periodicTheta_one_one_div (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    periodicTheta F 1 (1/x) = -I * (x : ℂ) * (Real.sqrt (x/q) : ℂ) *
      periodicTheta (fun k => ZMod.dft F (-k)) 1 x := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have ht : 0 < x/q := div_pos hx (Nat.cast_pos.mpr (NeZero.pos q))
  have hinv : (q : ℝ)*(1/x) = (x/q)⁻¹ := by rw [inv_div]; ring
  have hK (a : ZMod q) : oddKernel (ZMod.toAddCircle a) ((q : ℝ)*(1/x)) =
      ((x/q)*Real.sqrt (x/q))*sinKernel (ZMod.toAddCircle a) (x/q) := by
    rw [oddKernel_functional_equation, hinv, Real.inv_rpow ht.le, one_div, one_div, inv_inv, inv_inv,
      show (3/2 : ℝ)=1+(1/2 : ℝ) by norm_num, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]
  have hc : (q : ℂ) * ((x/q : ℝ) : ℂ) = (x : ℂ) := by
    exact_mod_cast (show (q : ℝ)*(x/q) = x by field_simp [hq])
  calc
    _ = (x : ℂ) * (Real.sqrt (x/q) : ℂ) *
          ∑ a : ZMod q, F a * (sinKernel (ZMod.toAddCircle a) (x/q) : ℂ) := by
      rw [periodicTheta_one_eq_oddKernel F (one_div_pos.mpr hx), mul_sum, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [hK, Complex.ofReal_mul, Complex.ofReal_mul, ← hc]
      ring
    _ = _ := by rw [sum_sinKernel_eq_fourierTheta F hx]; ring

end AnalyticNumberTheory.AnalyticTools
