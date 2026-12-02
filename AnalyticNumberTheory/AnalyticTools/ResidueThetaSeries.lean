import AnalyticNumberTheory.AnalyticTools.Summation.IntegerResidueSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Gaussian theta series with periodic coefficients

Splitting the integer variable into residue classes expresses the zeroth
and first Gaussian moments by translated Hurwitz kernels. The first
moment acquires one factor of q under rescaling.
-/

noncomputable section

open Finset Complex HurwitzZeta
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- The jth bilateral Gaussian theta moment of a periodic complex array. -/
def periodicTheta (F : ZMod q → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, F n * (n : ℂ)^j * (Real.exp (-Real.pi*(n : ℝ)^2*x/q) : ℂ)

private theorem residue_gaussian (a : ZMod q) (n : ℤ) (x : ℝ) :
    Real.exp (-Real.pi*((a.val : ℤ)+(q : ℤ)*n : ℤ)^2*x/q) =
      Real.exp (-Real.pi*((n : ℝ)+(a.val : ℝ)/q)^2*((q : ℝ)*x)) := by
  congr 1
  push_cast
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℝ) ≠ 0)]
  ring

/-- The bilateral Gaussian sum converges to a finite combination of translated even kernels. -/
theorem hasSum_periodicTheta_zero (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ => F n * (Real.exp (-Real.pi*(n : ℝ)^2*x/q) : ℂ))
      (∑ a : ZMod q, F a * (evenKernel (ZMod.toAddCircle a) ((q : ℝ)*x) : ℂ)) := by
  apply hasSum_int_of_residue_classes (q := q)
  intro a
  have ht : 0 < (q : ℝ)*x := mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) hx
  rw [ZMod.toAddCircle_apply]
  apply ((Complex.hasSum_ofReal.mpr (hasSum_int_evenKernel ((a.val : ℝ)/q) ht)).mul_left
    (F a)).congr_fun
  intro n
  rw [residue_gaussian]
  simp

/-- The zeroth theta moment is the finite sum of translated even Hurwitz kernels. -/
theorem periodicTheta_zero_eq_evenKernel (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    periodicTheta F 0 x =
      ∑ a : ZMod q, F a * (evenKernel (ZMod.toAddCircle a) ((q : ℝ)*x) : ℂ) := by
  simpa only [periodicTheta, pow_zero, mul_one] using (hasSum_periodicTheta_zero F hx).tsum_eq

/-- The bilateral first Gaussian moment converges to a finite combination of translated odd kernels. -/
theorem hasSum_periodicTheta_one (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ => F n * (n : ℂ) * (Real.exp (-Real.pi*(n : ℝ)^2*x/q) : ℂ))
      ((q : ℂ) * ∑ a : ZMod q, F a * (oddKernel (ZMod.toAddCircle a) ((q : ℝ)*x) : ℂ)) := by
  rw [mul_sum]
  apply hasSum_int_of_residue_classes (q := q)
  intro a
  have ht : 0 < (q : ℝ)*x := mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) hx
  rw [ZMod.toAddCircle_apply, ← mul_assoc]
  apply ((Complex.hasSum_ofReal.mpr (hasSum_int_oddKernel ((a.val : ℝ)/q) ht)).mul_left
    ((q : ℂ)*F a)).congr_fun
  intro n
  rw [residue_gaussian]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
    zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_intCast]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0)]
  ring

/-- The first theta moment is q times the finite sum of translated odd Hurwitz kernels. -/
theorem periodicTheta_one_eq_oddKernel (F : ZMod q → ℂ) {x : ℝ} (hx : 0 < x) :
    periodicTheta F 1 x =
      (q : ℂ) * ∑ a : ZMod q, F a * (oddKernel (ZMod.toAddCircle a) ((q : ℝ)*x) : ℂ) := by
  simpa only [periodicTheta, pow_one] using (hasSum_periodicTheta_one F hx).tsum_eq

end AnalyticNumberTheory.AnalyticTools
