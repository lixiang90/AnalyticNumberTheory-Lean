import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Fourier bounds for finite difference sums

On a finite cyclic group, summing F over all ordered differences gives
its Fourier coefficients weighted by squared exponential sums. For
distinct sample points these nonnegative weights have total q times the
number of points.
-/

noncomputable section

open Finset Complex
open scoped ComplexConjugate Classical

namespace AnalyticNumberTheory.ExponentialSums

variable {q : ℕ} [NeZero q] {ι : Type*}

private theorem phase_sub (k x y : ZMod q) :
    ZMod.stdAddChar (k*(x-y)) = ZMod.stdAddChar (k*x)*conj (ZMod.stdAddChar (k*y)) := by
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Fourier inversion expresses the ordered difference sum in terms of squared sample exponential sums. -/
theorem sum_differences_mul_level_eq_dft (F : ZMod q → ℂ) (s : Finset ι) (u : ι → ZMod q) :
    (q : ℂ)*(∑ i ∈ s, ∑ j ∈ s, F (u i-u j)) =
      ∑ k : ZMod q, ZMod.dft F k * ((‖∑ i ∈ s, ZMod.stdAddChar (k*u i)‖^2 : ℝ) : ℂ) := by
  have hinv (z : ZMod q) : (q : ℂ)*F z = ∑ k : ZMod q, ZMod.stdAddChar (k*z)*ZMod.dft F k := by
    have h := ZMod.invDFT_apply (ZMod.dft F) z
    simp only [LinearEquiv.symm_apply_apply, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)), one_mul]
  calc
    _ = ∑ i ∈ s, ∑ k : ZMod q, ∑ j ∈ s, ZMod.stdAddChar (k*(u i-u j))*ZMod.dft F k := by
      simp only [mul_sum, hinv]
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ k : ZMod q, ∑ i ∈ s, ∑ j ∈ s, ZMod.stdAddChar (k*(u i-u j))*ZMod.dft F k := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      rw [Complex.sq_norm, ← Complex.mul_conj]
      simp only [map_sum, sum_mul, mul_sum]
      rw [sum_comm (s := s) (t := s)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [phase_sub]
      ring

/-- The squared sample exponential sums have total energy q times the number of distinct points. -/
theorem sum_sq_norm_sample_phase (s : Finset ι) (u : ι → ZMod q) (hu : Set.InjOn u s) :
    (∑ k : ZMod q, ‖∑ i ∈ s, ZMod.stdAddChar (k*u i)‖^2) = (q : ℝ)*(s.card : ℝ) := by
  let δ (a : ZMod q) : ℂ := if a=0 then 1 else 0
  have hd (k : ZMod q) : ZMod.dft δ k = 1 := by
    simp [ZMod.dft_apply, δ, smul_eq_mul, mul_ite]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, δ (u i-u j)) = (s.card : ℂ) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℂ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_eq_single i]
        · simp [δ]
        · intro j hj hji
          have h : u i-u j ≠ 0 := fun h => hji (hu hi hj (sub_eq_zero.mp h)).symm
          simp [δ, h]
        · exact fun h => (h hi).elim
      _ = _ := by simp
  have h := sum_differences_mul_level_eq_dft δ s u
  rw [hdiag] at h
  simp only [hd, one_mul, ← Complex.ofReal_sum] at h
  exact_mod_cast h.symm

/-- A uniform bound B for the finite Fourier coefficients gives B times the sample size for the difference sum. -/
theorem norm_sum_differences_le_of_dft (F : ZMod q → ℂ) {B : ℝ} (hF : ∀ k, ‖ZMod.dft F k‖ ≤ B)
    (s : Finset ι) (u : ι → ZMod q) (hu : Set.InjOn u s) :
    ‖∑ i ∈ s, ∑ j ∈ s, F (u i-u j)‖ ≤ B*(s.card : ℝ) := by
  have he := congrArg norm (sum_differences_mul_level_eq_dft F s u)
  rw [norm_mul, Complex.norm_natCast] at he
  apply le_of_mul_le_mul_left (a := (q : ℝ)) _ (Nat.cast_pos.mpr (NeZero.pos q))
  calc
    _ = _ := he
    _ ≤ ∑ k : ZMod q, B*‖∑ i ∈ s, ZMod.stdAddChar (k*u i)‖^2 := by
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hF k) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, sum_sq_norm_sample_phase s u hu]; ring

end AnalyticNumberTheory.ExponentialSums
