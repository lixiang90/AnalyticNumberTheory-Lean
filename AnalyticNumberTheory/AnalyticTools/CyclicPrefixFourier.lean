module

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Fourier coefficients of cumulative sums on a finite cycle

For a function of mean zero the cumulative sum up to a representative
has the original function as its cyclic first difference. Translation
then gives all of its nonzero discrete Fourier coefficients.
-/

public noncomputable section

open Finset

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- Sum the values strictly before the representative in the first period. -/
def cyclicPrefix {A : Type*} [AddCommMonoid A] (f : ZMod q → A) (a : ZMod q) : A :=
  ∑ n ∈ range a.val, f n

/-- For a period of sum zero the cyclic forward difference recovers the original summand. -/
theorem cyclicPrefix_add_one {A : Type*} [AddCommMonoid A] (f : ZMod q → A)
    (hf : ∑ n ∈ range q, f n = 0) (a : ZMod q) :
    cyclicPrefix f (a+1) = cyclicPrefix f a + f a := by
  have hv : (a+1).val = (a.val+1)%q := by
    rw [show a+1 = ((a.val+1 : ℕ) : ZMod q) by simp, ZMod.val_natCast]
  by_cases ha : a.val+1 < q
  · simp only [cyclicPrefix, hv, Nat.mod_eq_of_lt ha, sum_range_succ, ZMod.natCast_zmod_val]
  · have he : a.val+1 = q := by have := a.val_lt; omega
    have hs := (congrArg (fun N : ℕ => ∑ n ∈ range N, f (n : ZMod q)) he).trans hf
    change (∑ n ∈ range (a.val+1), f (n : ZMod q)) = 0 at hs
    rw [sum_range_succ, ZMod.natCast_zmod_val] at hs
    simpa only [cyclicPrefix, hv, he, Nat.mod_self, range_zero, sum_empty] using hs.symm

private theorem stdAddChar_shift_phase (a k : ZMod q) :
    ZMod.stdAddChar (-(a*k)) = ZMod.stdAddChar k * ZMod.stdAddChar (-((a+1)*k)) := by
  calc
    _ = ZMod.stdAddChar (k + -((a+1)*k)) :=
      congrArg (fun z : ZMod q => ZMod.stdAddChar z) (by ring)
    _ = _ := ZMod.stdAddChar.map_add_eq_mul _ _

private theorem sum_translate_one (G : ZMod q → ℂ) :
    (∑ a : ZMod q, G (a+1)) = ∑ a : ZMod q, G a :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) G

private theorem sum_shift_phase (F : ZMod q → ℂ) (k : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (-(a*k)) * F (a+1)) =
      ∑ a : ZMod q, ZMod.stdAddChar k * (ZMod.stdAddChar (-(a*k)) * F a) := by
  let G (a : ZMod q) := ZMod.stdAddChar k * (ZMod.stdAddChar (-(a*k)) * F a)
  calc
    _ = ∑ a : ZMod q, G (a+1) := by
      apply sum_congr rfl
      intro a _
      exact (congrArg (fun z : ℂ => z * F (a+1)) (stdAddChar_shift_phase a k)).trans (mul_assoc ..)
    _ = _ := sum_translate_one G

/-- Translating the input forward by one multiplies Fourier coefficient k by exp(2πik/q). -/
theorem dft_translate_one (F : ZMod q → ℂ) (k : ZMod q) :
    ZMod.dft (N := q) (fun a : ZMod q => F (a+1)) k = ZMod.stdAddChar k * ZMod.dft F k := by
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  exact sum_shift_phase F k

/-- The boundary factor times the transform of the cumulative sum is the transform of its summand. -/
theorem dft_cyclicPrefix_mul (f : ZMod q → ℂ) (hf : ∑ n ∈ range q, f n = 0) (k : ZMod q) :
    (ZMod.stdAddChar k - 1) * ZMod.dft (cyclicPrefix f) k = ZMod.dft f k := by
  have he : (fun a => cyclicPrefix f (a+1)) = cyclicPrefix f + f := funext (cyclicPrefix_add_one f hf)
  have h := dft_translate_one (cyclicPrefix f) k
  rw [he, map_add, Pi.add_apply] at h
  linear_combination -h

/-- The nonconstant Fourier coefficients of a cyclic prefix sum are given by division by the boundary factor. -/
theorem dft_cyclicPrefix_of_ne_zero (f : ZMod q → ℂ) (hf : ∑ n ∈ range q, f n = 0)
    {k : ZMod q} (hk : k ≠ 0) :
    ZMod.dft (cyclicPrefix f) k = ZMod.dft f k / (ZMod.stdAddChar k - 1) := by
  have hn : ZMod.stdAddChar k ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := q)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne hk
  exact (eq_div_iff (sub_ne_zero.mpr hn)).mpr ((mul_comm ..).trans (dft_cyclicPrefix_mul f hf k))

end AnalyticNumberTheory.AnalyticTools
