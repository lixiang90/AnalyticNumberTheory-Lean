import AnalyticNumberTheory.DirichletLFunctions.GlobalCharacterZeroPoles

/-! # A global local-pole formula for the ordinary Dirichlet L-function -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- At a nonzero value of an ordinary L-function of level at least two, its gamma
argument avoids every nonpositive integer, including at real points. -/
theorem gamma_argument_mem_nonPoleSet_of_LFunction_ne_zero (hq : 2 ≤ q) {s : ℂ} (hL : χ.LFunction s ≠ 0) :
    (s+(parityExp χ:ℂ))/2 ∈ nonPoleSet := by
  intro n hn
  apply hL
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inr (by omega)),gammaFactor_eq_pi_mul_Gamma,
    (gamma_eq_zero_iff _).mpr ⟨n,hn⟩,mul_zero,div_zero]

/-- Throughout the complex plane the logarithmic derivative of an ordinary primitive
L-function is the sum of its poles in the closed unit ordinate window up to a logarithm
and one half the reciprocal distance of its gamma argument to the poles of gamma. -/
theorem exists_LFunction_global_zero_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ s : ℂ, χ.LFunction s ≠ 0 →
      ‖logDeriv χ.LFunction s - ∑ ρ ∈ characterZeroWindow χ s.im 1,
        (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹‖ ≤
        (poleDistance ((s+(parityExp χ:ℂ))/2))⁻¹/2+C*Real.log ((q:ℝ)*(‖s‖+2)) := by
  obtain ⟨A,hA,HA⟩ := exists_characterXi_global_zero_bound
  refine ⟨A+13,by positivity,?_⟩
  intro q _ hq χ hp s hL
  let z := (s+(parityExp χ:ℂ))/2
  let X := (q:ℝ)*(‖s‖+2)
  let Z := ∑ ρ ∈ characterZeroWindow χ s.im 1, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹
  have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hk : (parityExp χ:ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
  have hz := gamma_argument_mem_nonPoleSet_of_LFunction_ne_zero hq hL
  have hG : χ.gammaFactor s ≠ 0 := by
    rw [gammaFactor_eq_pi_mul_Gamma]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (gamma_ne_zero hz)
  have hF : χ.completedLFunction s ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ (.inr (by omega)) hG]; exact mul_ne_zero hL hG
  have hX : characterXi χ s ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))) hF
  have hzlog : Real.log (‖z‖+2) ≤ Real.log X := by
    apply Real.log_le_log (by positivity)
    have hh := norm_add_le s (parityExp χ:ℂ)
    rw [Complex.norm_natCast] at hh
    rw [show ‖z‖=‖s+(parityExp χ:ℂ)‖/2 by simp [z]]
    change _ ≤ (q:ℝ)*(‖s‖+2)
    nlinarith only [hh,hk,norm_nonneg s,mul_le_mul_of_nonneg_right hq₂ (show 0≤‖s‖+2 by positivity)]
  obtain ⟨hlog,hqlog,_⟩ := conductor_log_bounds hq (norm_nonneg s)
  change 1≤Real.log X at hlog
  change Real.log (q:ℝ) ≤ Real.log X at hqlog
  have hD := norm_logDeriv_characterXi_sub_LFunction (isPrimitive_ne_one hp hq) hq hL
  change ‖logDeriv (characterXi χ) s-logDeriv χ.LFunction s‖ ≤
    (Real.log (q:ℝ)+Real.log Real.pi+‖AnalyticTools.Gamma.digamma z‖)/2 at hD
  have hψ := norm_digamma_le_poleDistance_inv_add_log (s:=z) hz
  have hxi := HA hq hp s hX
  change ‖logDeriv (characterXi χ) s-Z‖ ≤ A*Real.log X at hxi
  have hT := norm_sub_le (logDeriv (characterXi χ) s-Z) (logDeriv (characterXi χ) s-logDeriv χ.LFunction s)
  rw [show logDeriv (characterXi χ) s-Z-(logDeriv (characterXi χ) s-logDeriv χ.LFunction s)=
    logDeriv χ.LFunction s-Z by abel] at hT
  change ‖logDeriv χ.LFunction s-Z‖ ≤ (poleDistance z)⁻¹/2+(A+13)*Real.log X
  nlinarith only [hT,hxi,hD,hψ,hzlog,hlog,hqlog,Real.log_le_sub_one_of_pos Real.pi_pos,
    Real.pi_lt_four,Real.log_two_lt_d9]

end AnalyticNumberTheory.DirichletLFunctions
