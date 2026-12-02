import AnalyticNumberTheory.DirichletLFunctions.QuadraticValueConstants
import AnalyticNumberTheory.DirichletLFunctions.EulerFactorLowerBounds

/-! # A numerical lower bound for every real nonprincipal value at one -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.DirichletLFunctions

/-- At arbitrary level q the bound √q L(1,χ) ≥ π/(12√2) holds
for every real nonprincipal character, including induced characters. -/
theorem real_character_value_pi_lower_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hn : χ≠1) (hr : IsReal χ) : Real.pi/(12*Real.sqrt 2)≤Real.sqrt q*(χ.LFunction 1).re := by
  let _ := neZero_conductor χ
  have hd := three_le_conductor_of_ne_one hn
  have hn' := isPrimitive_ne_one χ.primitiveCharacter_isPrimitive (by omega)
  have hr' := (isReal_primitiveCharacter_iff χ).mpr hr
  have hp := real_primitive_value_pi_lower_bound hr' hn' χ.primitiveCharacter_isPrimitive
  have H := norm_LFunction_changeLevel_one_lower χ.conductor_dvd_level hn'
  rw [χ.changeLevel_primitiveCharacter] at H
  have he {d : ℕ} [NeZero d] {ξ : DirichletCharacter ℂ d} (h : ξ≠1) (h' : IsReal ξ) :
      ‖ξ.LFunction 1‖=(ξ.LFunction 1).re := by
    have hi : (ξ.LFunction 1).im=0 := by simpa using LFunction_real_im_zero h h' 1
    rw [←Complex.abs_re_eq_norm.mpr hi,abs_of_pos (LFunction_one_pos_of_isReal h h')]
  rw [he hn hr,he hn' hr'] at H
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos χ.conductor) : (0:ℝ)<χ.conductor)
  rw [div_le_iff₀ (mul_pos (by norm_num) hs)] at hp
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hp,mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤12)]

end AnalyticNumberTheory.DirichletLFunctions
