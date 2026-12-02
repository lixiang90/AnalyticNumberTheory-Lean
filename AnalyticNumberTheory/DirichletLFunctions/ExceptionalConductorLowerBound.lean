import AnalyticNumberTheory.AnalyticTools.LogarithmicConductorInversion
import AnalyticNumberTheory.DirichletLFunctions.EffectiveRealZero
import AnalyticNumberTheory.DirichletLFunctions.ConductorZeros
import AnalyticNumberTheory.DirichletLFunctions.OddRealCharacters

/-! # Effective lower bounds on the conductor of a possible exceptional zero -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- At a positive real zero the explicit Page-type gap can be expressed in
terms of the primitive conductor even if the character is imprimitive. -/
theorem effective_real_zero_conductor_gap {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hr : IsReal χ) (hn : χ ≠ 1) {β : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ)=0) :
    1/(12960*Real.sqrt χ.conductor*(Real.log ((χ.conductor:ℝ)+2))^3) ≤ 1-β := by
  let _ := neZero_conductor χ
  have hc := three_le_conductor_of_ne_one hn
  have hp : χ.primitiveCharacter ≠ 1 := isPrimitive_ne_one χ.primitiveCharacter_isPrimitive (by omega)
  have hβ' : β < 1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hz
  have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter
    (s:=(β:ℂ)) hβ hβ').1
  rw [χ.changeLevel_primitiveCharacter] at he
  exact real_zero_effective_gap (by omega) ((isReal_primitiveCharacter_iff χ).mpr hr) hp (he.mp hz)

/-- If a real zero lies within A/log X of one, its primitive conductor is
at least (log X)² / (max(1,349920 A)² (log log X)⁶). All constants, including
the threshold log X ≥ 3, are explicit. -/
theorem exceptional_conductor_effective_lower_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hr : IsReal χ) (hn : χ ≠ 1) {β A X : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β:ℂ)=0)
    (hA : 0 < A) (hX : 3 ≤ Real.log X) (hnear : 1-A/Real.log X ≤ β) :
    (Real.log X)^2/((max 1 (349920*A))^2*(Real.log (Real.log X))^6) ≤ χ.conductor := by
  have h := AnalyticNumberTheory.AnalyticTools.conductor_lower_bound_of_logarithmic_gap 3
    (Nat.cast_pos.mpr (conductor_pos χ)) (by norm_num : (0:ℝ)<12960) hA hX
    (effective_real_zero_conductor_gap hr hn hβ hz) hnear
  norm_num at h
  exact h

end AnalyticNumberTheory.DirichletLFunctions
