import AnalyticNumberTheory.DirichletLFunctions.TwoPointZeroExpansion

/-! # Partial fractions over the trivial and nontrivial zeros -/

noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The gamma contribution consists of the first trivial pole and an absolutely
convergent sum of centered poles spaced two units apart. -/
theorem hasSum_trivial_zero_poles {s : ℂ} (κ : ℕ) (hs : (s+(κ:ℂ))/2 ∈ nonPoleSet) :
    HasSum (fun n : ℕ => (s+(κ:ℂ)+2*((n:ℂ)+1))⁻¹-(2*((n:ℂ)+1))⁻¹)
      (-AnalyticTools.Gamma.digamma ((s+(κ:ℂ))/2)/2-(Real.eulerMascheroniConstant:ℂ)/2-(s+(κ:ℂ))⁻¹) := by
  let z := (s+(κ:ℂ))/2
  have hz : ∀ n : ℕ, z ≠ -(n:ℂ) := hs
  have hg := digamma_eq_neg_eulerMascheroni_sub_inv_add_tsum hz
  have hs₂ : s+(κ:ℂ) = 2*z := by dsimp [z]; ring
  let v (n : ℕ) := 1/((n:ℂ)+1)-1/((n:ℂ)+1+z)
  have H := ((summable_digamma_shifted_term hz).hasSum.mul_right (-(1/2:ℂ)))
  change HasSum (fun n => v n*(-(1/2:ℂ))) ((∑' n, v n)*(-(1/2:ℂ))) at H
  change AnalyticTools.Gamma.digamma z=-(Real.eulerMascheroniConstant:ℂ)-z⁻¹+∑' n, v n at hg
  change HasSum _ (-AnalyticTools.Gamma.digamma z/2-(Real.eulerMascheroniConstant:ℂ)/2-(s+(κ:ℂ))⁻¹)
  rw [show -AnalyticTools.Gamma.digamma z/2-(Real.eulerMascheroniConstant:ℂ)/2-(s+(κ:ℂ))⁻¹ =
    (∑' n, v n)*(-(1/2:ℂ)) by rw [hg,hs₂,mul_inv_rev]; ring]
  apply H.congr_fun
  intro n
  rw [show s+(κ:ℂ)+2*((n:ℂ)+1)=2*((n:ℂ)+1+z) by rw [hs₂]; ring,
    mul_inv_rev,mul_inv_rev]
  simp only [v,one_div]
  ring

/-- At any regular point, the logarithmic derivative of the ordinary primitive
L-function is a constant plus the centered simple poles of both classes of zeros.
Each nontrivial zero occurs with its analytic multiplicity. -/
theorem logDeriv_LFunction_eq_trivial_add_nontrivial_poles (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    {s : ℂ} (hL : χ.LFunction s ≠ 0) :
    logDeriv χ.LFunction s = logDeriv (characterXi χ) 0+
      ((Real.eulerMascheroniConstant:ℂ)+(Real.log Real.pi:ℂ)-(Real.log (q:ℝ):ℂ))/2+
      (s+(parityExp χ:ℂ))⁻¹+
      (∑' n : ℕ, ((s+(parityExp χ:ℂ)+2*((n:ℂ)+1))⁻¹-(2*((n:ℂ)+1))⁻¹))+
      ∑' ρ : CriticalStripZerosL χ, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*centeredPole (ρ:ℂ) s := by
  have hn := isPrimitive_ne_one hp hq
  have hG : χ.gammaFactor s ≠ 0 := by
    intro h; exact hL (by rw [LFunction_eq_completed_div_gammaFactor χ s (.inr (by omega)),h,div_zero])
  have hF : χ.completedLFunction s ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ (.inr (by omega)) hG]; exact mul_ne_zero hL hG
  have hX : characterXi χ s ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))) hF
  have hz : (s+(parityExp χ:ℂ))/2 ∈ nonPoleSet := by
    intro n he; apply hG
    rw [gammaFactor_eq_pi_mul_Gamma, (gamma_eq_zero_iff _).mpr ⟨n,he⟩,mul_zero]
  have hsplt := logDeriv_characterXi hn hF
  rw [logDeriv_completedLFunction_eq_add_gammaFactor χ hq (.inl hn) hL hG] at hsplt
  rw [(hasSum_trivial_zero_poles (parityExp χ) hz).tsum_eq,
    (hasSum_characterXi_centered_poles hp hq hX).tsum_eq,hsplt]
  ring

end AnalyticNumberTheory.DirichletLFunctions
