import AnalyticNumberTheory.DirichletLFunctions.ExplicitComplexZeroFree
import AnalyticNumberTheory.DirichletLFunctions.ExceptionalCharacterPowers

/-! # A two-zero inequality on the real axis -/

noncomputable section

open Complex Real Finset
open scoped Classical
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The real pole contributed by a zero when testing at the real point σ. -/
def realAxisZeroPole (σ : ℝ) (ρ : ℂ) : ℝ := (((σ : ℂ) - ρ)⁻¹).re

/-- The real pole has the Poisson-kernel expression in terms of the two coordinates of the zero. -/
theorem realAxisZeroPole_eq (σ : ℝ) (ρ : ℂ) :
    realAxisZeroPole σ ρ = (σ - ρ.re) / ((σ - ρ.re)^2 + ρ.im^2) := by
  rw [realAxisZeroPole, Complex.inv_re, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub, neg_mul_neg, sq]

/-- Two zeros of nonprincipal real characters at the same level contribute
their poles with leading coefficient α for one character and 3α for two
distinct characters. A zero may be used twice if its analytic order is at
least two. The zeros themselves need not be real. -/
theorem real_character_pair_pole_inequality :
    ∃ B : ℝ, 0 < B ∧ ∀ {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q},
      IsReal χ → χ ≠ 1 → IsReal ψ → ψ ≠ 1 → ∀ {ρ ν : ℂ},
      ρ ∈ CriticalStripZerosL χ → ν ∈ CriticalStripZerosL ψ →
      (χ = ψ → ρ = ν → 2 ≤ analyticOrderNatAt χ.LFunction ρ) →
      ∀ {σ : ℝ}, 1 < σ → σ ≤ 2 →
        realAxisZeroPole σ ρ + realAxisZeroPole σ ν ≤ 1/(σ-1) +
          (if χ = ψ then 1 else 3) * stechkinLogCoefficient * Real.log q +
          B * (1 + Real.log (Real.log ((q : ℝ) + 2))) := by
  classical
  obtain ⟨C, hC, H⟩ := stechkin_neg_re_logDeriv_conductor
  obtain ⟨D, hD, Z⟩ := neg_logDeriv_riemannZeta_real_le
  let B := D + 3*(C+1) + 14
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro q _ χ ψ hrχ hnχ hrψ hnψ ρ ν hρ hν hm σ hσ hσ'
  let E := Real.log (Real.log ((q : ℝ) + 2))
  let L := Real.log (q : ℝ)
  let α := stechkinLogCoefficient
  let V (η : DirichletCharacter ℂ q) := -(logDeriv η.LFunction (σ : ℂ)).re
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hE : 0 ≤ E := Real.log_nonneg ((Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9]))
  have hα : 0 ≤ α := by
    change 0 ≤ (1-1/Real.sqrt 5)/2
    have h : 1/Real.sqrt 5 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by norm_num)
    linarith
  have hlog₂ : α * Real.log 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hα
    have ha : α ≤ 553/2000 := stechkinLogCoefficient_le
    linarith only [h,ha]
  have ht (η : DirichletCharacter ℂ q) (hn : η ≠ 1) (A : Finset (CriticalStripZerosL η))
      (w : CriticalStripZerosL η → ℕ) (hw : ∀ z ∈ A, w z ≤ analyticOrderNatAt η.LFunction (z:ℂ)) :
      V η ≤ α * L - (∑ z ∈ A, (w z : ℝ) * realAxisZeroPole σ (z:ℂ)) +
        4 * (∑ z ∈ A, (w z : ℝ)) + 2*E + (C+1) := by
    have hd : (η.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) η.conductor_dvd_level
    have hf : 0 < (η.conductor : ℝ) := by exact_mod_cast conductor_pos η
    have hl := Real.log_le_log (mul_pos hf (by norm_num : (0:ℝ)<2))
      (mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ)≤2))
    rw [Real.log_mul (by positivity : (q:ℝ) ≠ 0) (by norm_num)] at hl
    have h := H hn (s:=(σ:ℂ)) (by simpa using hσ) A w hw
    simp only [ofReal_im, abs_zero, zero_add] at h
    change V η ≤ α * Real.log ((η.conductor:ℝ)*2) - _ + _ + 2*E + C at h
    change _ ≤ L + Real.log 2 at hl
    dsimp only [realAxisZeroPole]
    linarith only [h,mul_le_mul_of_nonneg_left hl hα,hlog₂]
  have hone (η : DirichletCharacter ℂ q) (hn : η ≠ 1) (z : ℂ) (hz : z ∈ CriticalStripZerosL η) :
      V η ≤ α*L - realAxisZeroPole σ z + 4 + 2*E + (C+1) := by
    let v : CriticalStripZerosL η := ⟨z,hz⟩
    have h := ht η hn {v} (fun _ => 1) (fun v _ => one_le_order_LFunction_zero hn v.property.2.2)
    simpa only [sum_singleton,Nat.cast_one,one_mul,mul_one,v] using h
  have hζ := Z σ ⟨hσ,hσ'⟩
  rw [neg_div,←logDeriv_apply,neg_re] at hζ
  by_cases he : χ = ψ
  · subst ψ
    let x : CriticalStripZerosL χ := ⟨ρ,hρ⟩
    let y : CriticalStripZerosL χ := ⟨ν,hν⟩
    have htwo : V χ ≤ α*L - (realAxisZeroPole σ ρ + realAxisZeroPole σ ν) + 8 + 2*E + (C+1) := by
      by_cases hxy : ρ = ν
      · subst ν
        have h := ht χ hnχ {x} (fun _ => 2) (by intro z hz; have := mem_singleton.mp hz; subst z; exact hm rfl rfl)
        simp only [sum_singleton, Nat.cast_ofNat] at h
        change V χ ≤ α*L - 2*realAxisZeroPole σ ρ + 4*2 + 2*E + (C+1) at h
        linarith only [h]
      · have hne : x ≠ y := fun h => hxy (congrArg Subtype.val h)
        have h := ht χ hnχ {x,y} (fun _ => 1) (fun v _ => one_le_order_LFunction_zero hnχ v.property.2.2)
        simp only [sum_insert (notMem_singleton.mpr hne),sum_singleton,Nat.cast_one,one_mul] at h
        change V χ ≤ α*L - (realAxisZeroPole σ ρ + realAxisZeroPole σ ν) + 4*(1+1) + 2*E + (C+1) at h
        linarith only [h]
    have hpos := self_shifted_four_logDeriv_power_nonpos hrχ hσ 0 0
    simp only [signedTaylorCoeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      iteratedDeriv_zero,one_mul,Complex.ofReal_zero,zero_mul,add_zero] at hpos
    have hpos' : (logDeriv riemannZeta (σ:ℂ)).re + -V χ + (logDeriv riemannZeta (σ:ℂ)).re + -V χ ≤ 0 := by
      simpa only [V,neg_neg] using hpos
    rw [if_pos rfl, one_mul]
    change _ ≤ 1/(σ-1) + α*L + B*(1+E)
    dsimp only [B]
    linarith only [htwo,hpos',hζ,hC,hD,hE,mul_nonneg hD.le hE,mul_nonneg hC.le hE]
  · have hprod : χ * ψ ≠ 1 := by
      intro hp
      have hs := (isReal_iff_sq_eq_one χ).mp hrχ
      exact he (calc
        χ = χ*(χ*ψ) := by rw [hp,mul_one]
        _ = ψ := by rw [←mul_assoc,←sq,hs,one_mul])
    have h₁ := hone χ hnχ ρ hρ
    have h₂ := hone ψ hnψ ν hν
    have h₃ := ht (χ*ψ) hprod ∅ (fun _ => 0) (by simp)
    simp only [sum_empty,sub_zero,mul_zero,add_zero] at h₃
    have hpos := shifted_four_logDeriv_power_nonpos hrχ ψ hσ 0 0
    simp only [signedTaylorCoeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      iteratedDeriv_zero,one_mul,Complex.ofReal_zero,zero_mul,add_zero] at hpos
    have hpos' : (logDeriv riemannZeta (σ:ℂ)).re + -V χ + -V ψ + -V (χ*ψ) ≤ 0 := by
      simpa only [V,neg_neg] using hpos
    rw [if_neg he]
    change _ ≤ 1/(σ-1) + 3*α*L + B*(1+E)
    dsimp only [B]
    linarith only [h₁,h₂,h₃,hpos',hζ,hE,mul_nonneg hD.le hE,mul_nonneg hC.le hE]

end AnalyticNumberTheory.DirichletLFunctions
