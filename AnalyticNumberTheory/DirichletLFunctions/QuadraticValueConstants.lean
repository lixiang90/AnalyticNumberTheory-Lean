import AnalyticNumberTheory.DirichletLFunctions.TwelfthCharacterValues
import AnalyticNumberTheory.DirichletLFunctions.EvenPrimitiveValueBound
import AnalyticNumberTheory.DirichletLFunctions.ArithmeticConductorGap

/-! # A common numerical bound for quadratic values and exceptional conductors -/

noncomputable section

open Real
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- A nonprincipal real primitive L-value at one is at least π/(12√q),
uniformly over both parities. -/
theorem real_primitive_value_pi_lower_bound (hr : IsReal χ) (hn : χ ≠ 1) (hp : χ.IsPrimitive) :
    Real.pi / (12*Real.sqrt q) ≤ (χ.LFunction 1).re := by
  rcases χ.even_or_odd with he | ho
  · apply le_trans _ (even_real_primitive_value_lower_bound hr hn hp he)
    calc
      _ = (Real.pi/12) / Real.sqrt q := by ring
      _ ≤ (Real.log 2/2) / Real.sqrt q := div_le_div_of_nonneg_right
        (by linarith only [Real.pi_lt_four,Real.log_two_gt_d9]) (Real.sqrt_nonneg _)
      _ = _ := by ring
  · exact odd_real_primitive_twelfth_lower_bound hr hp ho

/-- Every positive real zero of a nonprincipal real character lies at least
π/(864√f log²(f+2)) below one, where f is the primitive conductor. -/
theorem real_zero_conductor_pi_gap (hr : IsReal χ) (hn : χ ≠ 1)
    {β : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ) = 0) :
    Real.pi/(864*Real.sqrt χ.conductor*(Real.log ((χ.conductor:ℝ)+2))^2) ≤ 1-β := by
  let _ := neZero_conductor χ
  have hc := three_le_conductor_of_ne_one hn
  have hp : χ.primitiveCharacter ≠ 1 := isPrimitive_ne_one χ.primitiveCharacter_isPrimitive (by omega)
  have hβ' : β < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hz
  have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter
    (s:=(β:ℂ)) hβ hβ').1
  rw [χ.changeLevel_primitiveCharacter] at he
  have H := real_zero_gap_of_value_lower_bound hp (he.mp hz)
    ((real_primitive_value_pi_lower_bound ((isReal_primitiveCharacter_iff χ).mpr hr) hp
      χ.primitiveCharacter_isPrimitive).trans (Complex.re_le_norm _))
  convert H using 1
  ring

/-- The π-valued gap gives the explicit coefficient 7776/π in the
fourth-power log-log lower bound for the exceptional conductor. -/
theorem exceptional_conductor_pi_lower_bound (hr : IsReal χ) (hn : χ ≠ 1)
    {β A X : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ)=0)
    (hA : 0 < A) (hX : 3 ≤ Real.log X) (hnear : 1-A/Real.log X ≤ β) :
    (Real.log X)^2/((max 1 ((7776/Real.pi)*A))^2*(Real.log (Real.log X))^4) ≤ χ.conductor := by
  have hgap := real_zero_conductor_pi_gap hr hn hβ hz
  have he : 1/((864/Real.pi)*Real.sqrt χ.conductor*(Real.log ((χ.conductor:ℝ)+2))^2) ≤ 1-β := by
    convert hgap using 1
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
    ring
  have H := conductor_lower_bound_of_logarithmic_gap 2 (Nat.cast_pos.mpr (conductor_pos χ))
    (by positivity : (0:ℝ)<864/Real.pi) hA hX he hnear
  rw [show (3:ℝ)^2*(864/Real.pi) = 7776/Real.pi by ring] at H
  exact H

end AnalyticNumberTheory.DirichletLFunctions
