import AnalyticNumberTheory.AnalyticTools.PeriodicStepMean
import AnalyticNumberTheory.AnalyticTools.CyclicPrefixFourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Fourier coefficients of periodic mesh functions

Integrating a complex exponential separately on each mesh interval
factors the Fourier coefficient into a scalar and a discrete Fourier
transform of the array. This includes frequencies divisible by the mesh size.
-/

noncomputable section

open Finset Complex AddCircle

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- Integrating mesh weights against exp(cy) gives an explicit finite exponential sum. -/
theorem integral_residueStep_mul_cexp (F : ZMod q → ℂ) {c : ℂ} (hc : c ≠ 0) :
    (∫ y in (0 : ℝ)..1, residueStep F y * exp (c * (y : ℂ))) =
      (exp (c/q)-1)/c * ∑ j ∈ range q, F (j : ZMod q) * exp (c*(j : ℂ)/q) := by
  rw [integral_residueStep_mul F (g := fun y => exp (c * (y : ℂ))) (by fun_prop), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [integral_exp_mul_complex hc]
  push_cast
  have he : c * (((j : ℂ)+1)/q) = c*(j : ℂ)/q + c/q := by ring
  rw [he, exp_add]
  ring

/-- Fourier coefficients over [0,1] use the exponential with negative frequency. -/
theorem fourierCoeffOn_unit_eq_cexp (F : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (a := 0) (b := 1) zero_lt_one F n =
      ∫ y in (0 : ℝ)..1, F y * exp (-(2*(Real.pi : ℂ)*I*n) * (y : ℂ)) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, fourier_coe_apply, ofReal_one, smul_eq_mul, Int.cast_neg, mul_neg]
  apply intervalIntegral.integral_congr
  intro y _
  exact mul_comm _ _

/-- The ordinary nonzero Fourier coefficient of a mesh function equals its finite coefficient times
(exp(−2πin/q)−1)/(−2πin). -/
theorem fourierCoeffOn_residueStep (F : ZMod q → ℂ) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn (a := 0) (b := 1) zero_lt_one (residueStep F) n =
      (ZMod.stdAddChar (-(n : ZMod q))-1) / (-(2*(Real.pi : ℂ)*I*n)) * ZMod.dft F (n : ZMod q) := by
  let c : ℂ := -(2*(Real.pi : ℂ)*I*n)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hn))
  have hphase (j : ℕ) : exp (c*(j : ℂ)/q) = ZMod.stdAddChar (-((j : ZMod q)*(n : ZMod q))) := by
    have h := ZMod.stdAddChar_coe (N := q) (-((j : ℤ)*n))
    push_cast at h
    rw [h]
    apply congrArg exp
    dsimp only [c]
    ring
  have hcq : exp (c/q) = ZMod.stdAddChar (-(n : ZMod q)) := by simpa using hphase 1
  rw [fourierCoeffOn_unit_eq_cexp]
  change (∫ y in (0 : ℝ)..1, residueStep F y * exp (c*(y : ℂ))) = _
  rw [integral_residueStep_mul_cexp F hc, hcq]
  apply congrArg (fun z : ℂ => (ZMod.stdAddChar (-(n : ZMod q))-1)/c * z)
  rw [ZMod.dft_apply, sum_residues_eq_range]
  apply sum_congr rfl
  intro j _
  rw [hphase, smul_eq_mul, mul_comm]

end AnalyticNumberTheory.AnalyticTools
