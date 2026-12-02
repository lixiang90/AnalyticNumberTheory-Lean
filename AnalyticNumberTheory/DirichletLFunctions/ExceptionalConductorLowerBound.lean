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
  let f := (χ.conductor:ℝ)
  let L := Real.log X
  let l := Real.log L
  let K := max 1 (349920*A)
  have hf : 0 < f := by dsimp only [f]; exact_mod_cast conductor_pos χ
  have hfₗ : 0 < Real.log (f+2) := Real.log_pos (by linarith)
  have hK : 1 ≤ K := le_max_left ..
  have hk : 0 < K := zero_lt_one.trans_le hK
  change 3 ≤ L at hX
  have hL : 0 < L := by linarith
  have hl : 1 ≤ l := (Real.le_log_iff_exp_le hL).mpr (by linarith [Real.exp_one_lt_d9])
  have hlp : 0 < l := zero_lt_one.trans_le hl
  change L^2/(K^2*l^6) ≤ f
  have hden : 0 < K^2*l^6 := by positivity
  apply (div_le_iff₀ hden).mpr
  by_cases hsize : L^2 ≤ f
  · apply hsize.trans
    apply le_mul_of_one_le_right hf.le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hl)
  · have hlog : Real.log (f+2) ≤ 3*l := by
      have hc : f+2 ≤ L^3 := by nlinarith only [le_of_not_ge hsize,hX,sq_nonneg L,mul_nonneg (sq_nonneg L) (by linarith : 0≤L-2)]
      have hh := Real.log_le_log (by positivity : 0<f+2) hc
      simpa only [Real.log_pow,Nat.cast_ofNat] using hh
    have hg := effective_real_zero_conductor_gap hr hn hβ hz
    change 1/(12960*Real.sqrt f*(Real.log (f+2))^3) ≤ 1-β at hg
    change 1-A/L ≤ β at hnear
    have hgap : L ≤ A*(12960*Real.sqrt f*(Real.log (f+2))^3) := by
      have h := (div_le_div_iff₀ (by positivity : 0<12960*Real.sqrt f*(Real.log (f+2))^3) hL).mp
        (hg.trans (by linarith only [hnear] : 1-β ≤ A/L))
      linarith only [h]
    have hpow := pow_le_pow_left₀ hfₗ.le hlog 3
    have hroot : L ≤ K*Real.sqrt f*l^3 := by
      calc
        _ ≤ A*(12960*Real.sqrt f*(Real.log (f+2))^3) := hgap
        _ ≤ A*(12960*Real.sqrt f*(3*l)^3) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hA.le
        _ = (349920*A)*(Real.sqrt f*l^3) := by ring
        _ ≤ K*(Real.sqrt f*l^3) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
        _ = _ := by ring
    apply (pow_le_pow_left₀ hL.le hroot 2).trans_eq
    rw [mul_pow,mul_pow,Real.sq_sqrt hf.le]
    ring

end AnalyticNumberTheory.DirichletLFunctions
