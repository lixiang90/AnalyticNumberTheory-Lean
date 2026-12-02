import AnalyticNumberTheory.DirichletLFunctions.EvenPrimitiveValueBound
import AnalyticNumberTheory.DirichletLFunctions.OddPrimitiveValueBound
import AnalyticNumberTheory.DirichletLFunctions.ConductorZeros
import AnalyticNumberTheory.DirichletLFunctions.OddRealCharacters
import AnalyticNumberTheory.AnalyticTools.LogarithmicConductorInversion

/-! # Effective quadratic zero gaps in terms of the primitive conductor -/

noncomputable section

open Real
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Uniform numerical lower bound at one for all nonprincipal primitive real
characters, obtained from the two parity formulas. -/
theorem real_primitive_value_lower_bound_sqrt (hr : IsReal χ) (hn : χ ≠ 1) (hp : χ.IsPrimitive) :
    1/(8*Real.sqrt q) ≤ (χ.LFunction 1).re := by
  have hs := Real.sqrt_nonneg (q : ℝ)
  rcases χ.even_or_odd with he | ho
  · apply le_trans _ (even_real_primitive_value_lower_bound hr hn hp he)
    calc
      _ = (1/8)/Real.sqrt q := by ring
      _ ≤ (Real.log 2/2)/Real.sqrt q := div_le_div_of_nonneg_right (by linarith only [Real.log_two_gt_d9]) hs
      _ = _ := by ring
  · apply le_trans _ (odd_real_primitive_value_lower_bound hr hp ho)
    calc
      _ = (1/8)/Real.sqrt q := by ring
      _ ≤ (Real.pi/24)/Real.sqrt q := div_le_div_of_nonneg_right (by linarith only [Real.pi_gt_three]) hs
      _ = _ := by ring

/-- The effective arithmetic gap for a real zero at primitive level loses
only two powers of the conductor logarithm. -/
theorem real_primitive_arithmetic_zero_gap (hr : IsReal χ) (hn : χ ≠ 1) (hp : χ.IsPrimitive)
    {β : ℝ} (hz : χ.LFunction (β:ℂ) = 0) :
    1/(576*Real.sqrt q*(Real.log ((q:ℝ)+2))^2) ≤ 1-β := by
  have h := real_zero_gap_of_value_lower_bound hn hz
    ((real_primitive_value_lower_bound_sqrt hr hn hp).trans (Complex.re_le_norm _))
  convert h using 1
  ring

/-- The same arithmetic gap for positive real zeros of an induced character
uses the primitive conductor rather than the ambient level. -/
theorem real_zero_arithmetic_conductor_gap (hr : IsReal χ) (hn : χ ≠ 1)
    {β : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ) = 0) :
    1/(576*Real.sqrt χ.conductor*(Real.log ((χ.conductor:ℝ)+2))^2) ≤ 1-β := by
  let _ := neZero_conductor χ
  have hc := three_le_conductor_of_ne_one hn
  have hp : χ.primitiveCharacter ≠ 1 := isPrimitive_ne_one χ.primitiveCharacter_isPrimitive (by omega)
  have hβ' : β < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hz
  have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter
    (s:=(β:ℂ)) hβ hβ').1
  rw [χ.changeLevel_primitiveCharacter] at he
  exact real_primitive_arithmetic_zero_gap ((isReal_primitiveCharacter_iff χ).mpr hr) hp
    χ.primitiveCharacter_isPrimitive (he.mp hz)

/-- If the zero is within A/log X of one, its conductor is at least
(log X)² divided by max(1,5184 A)² (log log X)⁴. -/
theorem exceptional_conductor_arithmetic_lower_bound (hr : IsReal χ) (hn : χ ≠ 1)
    {β A X : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ)=0)
    (hA : 0 < A) (hX : 3 ≤ Real.log X) (hnear : 1-A/Real.log X ≤ β) :
    (Real.log X)^2/((max 1 (5184*A))^2*(Real.log (Real.log X))^4) ≤ χ.conductor := by
  have h := conductor_lower_bound_of_logarithmic_gap 2 (Nat.cast_pos.mpr (conductor_pos χ))
    (by norm_num : (0:ℝ) < 576) hA hX (real_zero_arithmetic_conductor_gap hr hn hβ hz) hnear
  norm_num at h
  exact h

end AnalyticNumberTheory.DirichletLFunctions
