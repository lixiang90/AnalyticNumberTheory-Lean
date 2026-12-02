import AnalyticNumberTheory.DirichletLFunctions.IntegralCharacterMoments
import AnalyticNumberTheory.DirichletLFunctions.ParityLogValues
import AnalyticNumberTheory.DirichletLFunctions.RealZeroValueBound

/-! # Twelfth-integrality of normalized odd quadratic values -/

noncomputable section

open Complex Real Finset

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For an odd real primitive character, 12 times the square root of its
level times L(1,χ) is a strictly positive integer multiple of π. -/
theorem odd_real_primitive_twelfth_quantization (hr : IsReal χ) (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∃ n : ℕ, 0 < n ∧ 12 * Real.sqrt q * (χ.LFunction 1).re = Real.pi * n := by
  have hn : χ ≠ 1 := by rintro rfl; exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one,ho⟩
  have hpos := LFunction_one_pos_of_isReal hn hr
  have him : (χ.LFunction 1).im = 0 := by simpa using LFunction_real_im_zero hn hr 1
  have hnorm := (Complex.abs_re_eq_norm.mpr him).symm
  rw [abs_of_pos hpos] at hnorm
  have hself : χ⁻¹ = χ := by rw [← star_char_eq_inv]; exact (isReal_iff_star_eq χ).mp hr
  let S : ℤ := characterResidueMoment (integralCharacter hr)
  have hS : (S : ℂ) = ∑ a : ZMod q, χ a * (a.val : ℂ) := by
    simp [S, characterResidueMoment, Int.cast_sum, Int.cast_mul]
  obtain ⟨k, hk⟩ := level_dvd_twelve_mul_characterResidueMoment (integralCharacter hr)
  have hk' : (12:ℝ)*(S:ℝ) = (q:ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hmag : (12:ℝ)*|(S:ℝ)| = (q:ℝ)*(k.natAbs:ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    simpa only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] using congrArg abs hk'
  have he := congrArg norm (LFunction_one_odd_eq_first_moment hp ho)
  rw [hself, ← hS, norm_div, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_intCast, norm_gaussSum_one_of_isPrimitive hp, hnorm] at he
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hs := Real.sqrt_pos.mpr hq
  rw [eq_div_iff hs.ne'] at he
  have H : 12 * Real.sqrt q * (χ.LFunction 1).re = Real.pi * (k.natAbs : ℝ) := by
    calc
      _ = 12*((χ.LFunction 1).re * Real.sqrt q) := by ring
      _ = (Real.pi/q)*(12*|(S:ℝ)|) := by rw [he]; ring
      _ = _ := by rw [hmag]; field_simp
  refine ⟨k.natAbs, ?_, H⟩
  by_contra! h
  have hz : k.natAbs = 0 := by omega
  rw [hz,Nat.cast_zero,mul_zero] at H
  exact (show 0 < 12 * Real.sqrt q * (χ.LFunction 1).re by positivity).ne' H

/-- A primitive odd real character has L(1,χ) ≥ π/(12√q), with no logarithmic loss. -/
theorem odd_real_primitive_twelfth_lower_bound (hr : IsReal χ) (hp : χ.IsPrimitive) (ho : χ.Odd) :
    Real.pi/(12 * Real.sqrt q) ≤ (χ.LFunction 1).re := by
  obtain ⟨n,hn,H⟩ := odd_real_primitive_twelfth_quantization hr hp ho
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [div_le_iff₀ (by positivity), mul_comm _ (12*Real.sqrt q), H]
  exact le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hn)

/-- Every real zero of an odd real primitive character has a fully effective
distance of at least π/(864√q log²(q+2)) below one. -/
theorem odd_real_primitive_twelfth_zero_gap (hr : IsReal χ) (hp : χ.IsPrimitive) (ho : χ.Odd)
    {β : ℝ} (hz : χ.LFunction (β:ℂ) = 0) :
    Real.pi/(864*Real.sqrt q*(Real.log ((q:ℝ)+2))^2) ≤ 1-β := by
  have hn : χ ≠ 1 := by rintro rfl; exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one,ho⟩
  have h := real_zero_gap_of_value_lower_bound hn hz
    ((odd_real_primitive_twelfth_lower_bound hr hp ho).trans (Complex.re_le_norm _))
  convert h using 1
  ring

end AnalyticNumberTheory.DirichletLFunctions
