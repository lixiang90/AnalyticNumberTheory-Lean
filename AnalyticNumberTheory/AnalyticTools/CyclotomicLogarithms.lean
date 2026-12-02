module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Principal logarithms of chords of the unit circle -/

public noncomputable section

open Complex Real

namespace AnalyticNumberTheory.AnalyticTools

/-- The principal logarithm of a chord written in terms of its positive
length and its argument in the open right half-plane. -/
theorem log_one_sub_exp_two_mul_I {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    Complex.log (1 - Complex.exp (((2 * θ : ℝ) : ℂ) * I)) =
      (Real.log (2 * Real.sin θ) : ℂ) + ((θ - Real.pi / 2 : ℝ) : ℂ) * I := by
  have hs : 0 < 2 * Real.sin θ := mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi h0 hπ)
  have he : 1 - Complex.exp (((2 * θ : ℝ) : ℂ) * I) =
      ((2 * Real.sin θ : ℝ) : ℂ) * Complex.exp (((θ - Real.pi / 2 : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp only [sub_re, one_re, Complex.exp_ofReal_mul_I_re, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero, Real.cos_sub_pi_div_two, Real.cos_two_mul]
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    · simp only [sub_im, one_im, Complex.exp_ofReal_mul_I_im, mul_im, ofReal_re, ofReal_im,
        zero_mul, add_zero, Real.sin_sub_pi_div_two, Real.sin_two_mul]
      ring
  rw [he, Complex.log_ofReal_mul hs (Complex.exp_ne_zero _), Complex.log_exp]
  all_goals simp only [mul_I_im, ofReal_re]; linarith [Real.pi_pos]

/-- Half the standard angle of a residue, represented in [0,π). -/
@[expose] def cyclotomicHalfAngle {q : ℕ} [NeZero q] (a : ZMod q) : ℝ := Real.pi * a.val / q

/-- Reflection inverts the root of unity and replaces its nonzero half-angle by π−θ. -/
theorem cyclotomicHalfAngle_neg {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    cyclotomicHalfAngle (-a) = Real.pi - cyclotomicHalfAngle a := by
  let _ : NeZero a := ⟨ha⟩
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [cyclotomicHalfAngle, cyclotomicHalfAngle, ZMod.val_neg_of_ne_zero, Nat.cast_sub a.val_le]
  field_simp

/-- The principal logarithm of 1−e(a/q) at each nonzero residue. -/
theorem log_one_sub_stdAddChar {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    Complex.log (1 - ZMod.stdAddChar a) =
      (Real.log (2 * Real.sin (cyclotomicHalfAngle a)) : ℂ) +
        ((cyclotomicHalfAngle a - Real.pi / 2 : ℝ) : ℂ) * I := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hp : (0 : ℝ) < a.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha))
  have h0 : 0 < cyclotomicHalfAngle a := div_pos (mul_pos Real.pi_pos hp) hq
  have hπ : cyclotomicHalfAngle a < Real.pi := (div_lt_iff₀ hq).mpr
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr a.val_lt) Real.pi_pos)
  rw [← log_one_sub_exp_two_mul_I h0 hπ, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 3
  simp only [cyclotomicHalfAngle, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

end AnalyticNumberTheory.AnalyticTools
