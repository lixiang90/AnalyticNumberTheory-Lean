import AnalyticNumberTheory.AnalyticTools.ResidueThetaSeries
import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier weights in the Gaussian cosine and sine kernels

Summing the translated kernels against a finite coefficient array
produces its positive-frequency transform. The first Gaussian moment
carries the factor −i from the sine kernel.
-/

noncomputable section

open Finset Complex HurwitzZeta

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- The negative discrete Fourier index gives the positive exponential phase on integer representatives. -/
theorem dft_neg_int_eq_sum_positive_phase (F : ZMod q → ℂ) (n : ℤ) :
    ZMod.dft F (-(n : ZMod q)) = ∑ a : ZMod q, F a *
      exp (2*Real.pi*I*(((a.val : ℝ)/q : ℝ) : ℂ)*n) := by
  rw [ZMod.dft_apply]
  apply sum_congr rfl
  intro a _
  have he : a*(n : ZMod q) = (((a.val : ℤ)*n : ℤ) : ZMod q) := by simp
  rw [mul_neg, neg_neg, smul_eq_mul, he, ZMod.stdAddChar_coe, mul_comm (exp _)]
  congr 2
  push_cast
  ring

/-- The cosine-kernel sum equals the zeroth theta moment of the positive-frequency Fourier transform. -/
theorem sum_cosKernel_eq_fourierTheta (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    (∑ a : ZMod q, F a * (cosKernel (ZMod.toAddCircle a) (x/q) : ℂ)) =
      periodicTheta (fun k => ZMod.dft F (-k)) 0 x := by
  have ht : 0 < x/q := div_pos hx (Nat.cast_pos.mpr (NeZero.pos q))
  have h a := (hasSum_int_cosKernel ((ZMod.val a : ℝ)/q) ht).mul_left (F a)
  simp only [ZMod.toAddCircle_apply]
  symm
  apply HasSum.tsum_eq
  apply (hasSum_sum (s := univ) (fun a _ => h a)).congr_fun
  intro n
  simp only [dft_neg_int_eq_sum_positive_phase, pow_zero, mul_one, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [show -Real.pi*(n : ℝ)^2*(x/q) = -Real.pi*(n : ℝ)^2*x/q by ring]
  ring

/-- The sine-kernel sum is −i times the first theta moment of the positive-frequency Fourier transform. -/
theorem sum_sinKernel_eq_fourierTheta (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    (∑ a : ZMod q, F a * (sinKernel (ZMod.toAddCircle a) (x/q) : ℂ)) =
      -I * periodicTheta (fun k => ZMod.dft F (-k)) 1 x := by
  have ht : 0 < x/q := div_pos hx (Nat.cast_pos.mpr (NeZero.pos q))
  have h a := (hasSum_int_sinKernel ((ZMod.val a : ℝ)/q) ht).mul_left (F a)
  simp only [ZMod.toAddCircle_apply, periodicTheta, pow_one, ← tsum_mul_left]
  symm
  apply HasSum.tsum_eq
  apply (hasSum_sum (s := univ) (fun a _ => h a)).congr_fun
  intro n
  simp only [dft_neg_int_eq_sum_positive_phase, sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [show -Real.pi*(n : ℝ)^2*(x/q) = -Real.pi*(n : ℝ)^2*x/q by ring]
  ring

end AnalyticNumberTheory.AnalyticTools
