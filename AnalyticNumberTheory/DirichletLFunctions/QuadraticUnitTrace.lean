import AnalyticNumberTheory.DirichletLFunctions.EvenCyclotomicUnits
import AnalyticNumberTheory.DirichletLFunctions.LegendreSpecialValues
import AnalyticNumberTheory.AnalyticTools.ConstantCyclotomicValues
import AnalyticNumberTheory.DirichletLFunctions.RealZeroValueBound

/-! # The integral trace of an even quadratic cyclotomic unit -/

noncomputable section

open Complex Real Polynomial
open scoped Polynomial
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For an even nonprincipal real character the sum of the positive chord
ratio and its inverse is an integer. -/
theorem even_chord_ratio_integral_trace (hr : IsReal χ) (hn : χ ≠ 1) (he : χ.Even) :
    let R := characterChordProduct χ 1 / characterChordProduct χ (-1)
    ∃ n : ℤ, (n : ℝ) = R + R⁻¹ := by
  intro R
  obtain ⟨v,hv⟩ := exists_negative_character_unit hr hn
  obtain ⟨P,H⟩ := exists_polynomial_even_chord_ratio hr hn he
  let T := P + P.comp (X^(v : ZMod q).val)
  apply integer_of_constant_cyclotomic_values (q:=q) T
  intro u
  simp only [T, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    eval_add, eval_comp, eval_pow, eval_X, stdAddChar_val_pow]
  rw [H u,H (u*v)]
  simp only [Units.val_mul,_root_.map_mul,hv,mul_neg_one,neg_neg]
  rcases real_character_unit_sign hr u with hu | hu <;> simp [R,hu,inv_div,add_comm]

/-- For a primitive even nonprincipal real character the trace of the chord
ratio is an integer at least three. -/
theorem even_primitive_chord_trace_ge_three (hr : IsReal χ) (hn : χ ≠ 1)
    (hp : χ.IsPrimitive) (he : χ.Even) :
    let R := characterChordProduct χ 1 / characterChordProduct χ (-1)
    3 ≤ R + R⁻¹ := by
  intro R
  obtain ⟨n,h⟩ := even_chord_ratio_integral_trace hr hn he
  have hq := three_le_level_of_ne_one hn
  have hpos : 0 < R := div_pos (characterChordProduct_pos (by omega) χ _) (characterChordProduct_pos (by omega) χ _)
  have hR : R ≠ 1 := by
    intro e
    have hl := even_real_primitive_log_chord_ratio hr hn hp he
    change |Real.log R| = _ at hl
    rw [e,Real.log_one,abs_zero] at hl
    have hne := χ.LFunction_ne_zero_of_one_le_re (.inl hn) (show 1 ≤ (1:ℂ).re by simp)
    exact (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))) (norm_pos_iff.mpr hne)).ne' hl.symm
  have htrace : 2 < R+R⁻¹ := by
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hR)
    by_contra! hle
    have hh' := mul_le_mul_of_nonneg_right hle hpos.le
    rw [add_mul,inv_mul_cancel₀ hpos.ne'] at hh'
    nlinarith only [hh,hh']
  change (n:ℝ) = R+R⁻¹ at h
  have hn₂ : (2:ℤ) < n := by exact_mod_cast (htrace.trans_eq h.symm)
  rw [← h]
  exact_mod_cast (show (3:ℤ) ≤ n by omega)

/-- A positive real number with trace x+1/x at least three stays a
logarithmic distance log((3+√5)/2) away from one. -/
theorem log_golden_ratio_sq_le_abs_log {x : ℝ} (hx : 0<x) (ht : 3≤x+x⁻¹) :
    Real.log ((3+Real.sqrt 5)/2) ≤ |Real.log x| := by
  let g := (3+Real.sqrt 5)/2
  have hg : 0 < g := by dsimp [g]; positivity
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hroot (y : ℝ) (hy : 1 ≤ y) (hty : 3 ≤ y+y⁻¹) : g ≤ y := by
    have hpy : 0 < y := by linarith
    have he := mul_le_mul_of_nonneg_right hty hpy.le
    rw [add_mul,inv_mul_cancel₀ hpy.ne'] at he
    by_contra! hlt
    have hsmall : 0 < y-(3-Real.sqrt 5)/2 := by linarith
    have H := mul_pos (sub_pos.mpr hlt) hsmall
    dsimp only [g] at H
    nlinarith only [H,he,h5]
  by_cases h : 1 ≤ x
  · exact (Real.log_le_log hg (hroot x h ht)).trans (le_abs_self _)
  · have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr (le_of_not_ge h)
    have ht' : 3 ≤ x⁻¹+(x⁻¹)⁻¹ := by simpa [add_comm] using ht
    have H := Real.log_le_log hg (hroot x⁻¹ hi ht')
    rw [Real.log_inv] at H
    exact H.trans (neg_le_abs _)

/-- Uniform even quadratic value bound with numerator log((3+√5)/2),
valid at all primitive conductors. -/
theorem even_real_primitive_golden_value_bound (hr : IsReal χ) (hn : χ ≠ 1)
    (hp : χ.IsPrimitive) (he : χ.Even) :
    Real.log ((3+Real.sqrt 5)/2) / Real.sqrt q ≤ (χ.LFunction 1).re := by
  have hq := three_le_level_of_ne_one hn
  have H := log_golden_ratio_sq_le_abs_log
    (div_pos (characterChordProduct_pos (by omega : 1<q) χ 1) (characterChordProduct_pos (by omega : 1<q) χ (-1)))
    (even_primitive_chord_trace_ge_three hr hn hp he)
  rw [even_real_primitive_log_chord_ratio hr hn hp he] at H
  have hpos := LFunction_one_pos_of_isReal hn hr
  have him : (χ.LFunction 1).im = 0 := by simpa using LFunction_real_im_zero hn hr 1
  rw [← Complex.abs_re_eq_norm.mpr him, abs_of_pos hpos, mul_comm] at H
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q)))).mpr H

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The real quadratic character modulo five attains the even value bound. -/
theorem legendre_five_attains_even_value_bound :
    (legendreCharacter 5).LFunction 1 = ((Real.log ((3+Real.sqrt 5)/2)/Real.sqrt 5 : ℝ):ℂ) := by
  rw [legendre_LFunction_five_one]
  have H : (3+Real.sqrt 5)/2 = ((1+Real.sqrt 5)/2)^2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  rw [H,Real.log_pow]
  norm_num

end AnalyticNumberTheory.DirichletLFunctions
