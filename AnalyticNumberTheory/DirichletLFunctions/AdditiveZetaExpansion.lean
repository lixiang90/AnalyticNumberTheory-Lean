import AnalyticNumberTheory.DirichletLFunctions.Characters
import AnalyticNumberTheory.DirichletLFunctions.GaussSums
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Additive zeta expansions of periodic and Dirichlet L-functions

Fourier inversion in the finite coefficient array gives a sum of
periodic zeta functions. Its zero-frequency coefficient is the array
sum, which determines when the identity can be evaluated at one.
-/

noncomputable section

open Finset HurwitzZeta
open scoped ZMod ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Express a periodic L-function in additive zeta functions with its finite Fourier coefficients. -/
theorem periodicLFunction_eq_sum_expZeta (F : ZMod q → ℂ) {s : ℂ} (hs : (∑ a, F a) = 0 ∨ s ≠ 1) :
    ZMod.LFunction F s = (q : ℂ)⁻¹ * ∑ k : ZMod q, ZMod.dft F k * expZeta (ZMod.toAddCircle k) s := by
  have h0 : (𝓕⁻ F) 0 = 0 ∨ s ≠ 1 := hs.imp_left fun h => by
    rw [ZMod.invDFT_apply', neg_zero, ZMod.dft_apply_zero, h, smul_zero]
  have H := ZMod.LFunction_dft (𝓕⁻ F) h0
  rw [LinearEquiv.apply_symm_apply] at H
  rw [H, ← Equiv.sum_comp (Equiv.neg (ZMod q)) (fun j => (𝓕⁻ F) j * expZeta (ZMod.toAddCircle (-j)) s)]
  simp only [Equiv.neg_apply, neg_neg, ZMod.invDFT_apply', smul_eq_mul, mul_assoc, mul_sum]

/-- For a character at arbitrary level the coefficient of the kth additive twist is G(χ,−k)/q. -/
theorem LFunction_eq_gauss_sum_expZeta (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = (q : ℂ)⁻¹ * ∑ k : ZMod q, gaussSum χ (-k) * expZeta (ZMod.toAddCircle k) s := by
  have H := periodicLFunction_eq_sum_expZeta (fun a => χ a)
    (hs.imp_left (fun h => sum_zmod_eq_zero_of_ne_one h))
  simpa only [DirichletCharacter.LFunction, dft_eq_gaussSum] using H

/-- A primitive character has additive-zeta expansion with inverse-character weights and leading factor 1/τ(χ⁻¹). -/
theorem LFunction_eq_inv_gauss_mul_expZeta {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = (gaussSum χ⁻¹ 1)⁻¹ * ∑ k : ZMod q, χ⁻¹ k * expZeta (ZMod.toAddCircle k) s := by
  have hneg : χ⁻¹ (-1) * χ (-1) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod q))]
  have hprod := gaussSum_one_mul_gaussSum_star_of_isPrimitive hp
  rw [star_char_eq_inv] at hprod
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hτ : gaussSum χ⁻¹ 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    have hunit : χ (-1) ≠ 0 := MulChar.apply_ne_zero_iff.mpr isUnit_one.neg
    exact (mul_ne_zero hunit hq) hprod.symm
  have hw (k : ZMod q) : (q : ℂ)⁻¹ * gaussSum χ (-k) = (gaussSum χ⁻¹ 1)⁻¹ * χ⁻¹ k := by
    rw [gaussSum_eq_inv_mul_of_isPrimitive hp, ← neg_one_mul k, map_mul]
    field_simp [hτ, hq]
    linear_combination (χ⁻¹ (-1) * χ⁻¹ k) * hprod + ((q : ℂ)*χ⁻¹ k) * hneg
  rw [LFunction_eq_gauss_sum_expZeta χ hs, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, hw]

end AnalyticNumberTheory.DirichletLFunctions
