import AnalyticNumberTheory.DirichletLFunctions.OrdinaryLocalZeroPoles

/-! # Removing the first trivial pole before horizontal integration -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- After subtracting the first trivial pole from the ordinary logarithmic
derivative, its difference from the completed logarithmic derivative uses ψ(z+1). -/
theorem logDeriv_characterXi_sub_regularized_LFunction (hn : χ ≠ 1) (hq : 2≤q) {s : ℂ} (hL : χ.LFunction s≠0) :
    logDeriv (characterXi χ) s-(logDeriv χ.LFunction s-(s+(parityExp χ:ℂ))⁻¹) =
      ((Real.log (q:ℝ):ℂ)-(Real.log Real.pi:ℂ)+AnalyticTools.Gamma.digamma ((s+(parityExp χ:ℂ))/2+1))/2 := by
  let z := (s+(parityExp χ:ℂ))/2
  have hz := gamma_argument_mem_nonPoleSet_of_LFunction_ne_zero hq hL
  have h₁ := digamma_add_one hz
  have h₂ := logDeriv_characterXi_sub_LFunction hn hq hL
  have hi : (s+(parityExp χ:ℂ))⁻¹=z⁻¹/2 := by
    rw [show s+(parityExp χ:ℂ)=2*z by dsimp [z]; ring,mul_inv_rev]; ring
  rw [h₁,hi]; dsimp only [z]; linear_combination h₂

/-- On −3/2 ≤ Re(s) ≤ 3, removing the first trivial pole and all nontrivial
poles in the closed unit window leaves O(log(q(|Im(s)|+2))), even near a trivial zero. -/
theorem exists_LFunction_first_pole_window_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ s : ℂ, -(3/2:ℝ)≤s.re → s.re≤3 → χ.LFunction s≠0 →
      ‖logDeriv χ.LFunction s-(s+(parityExp χ:ℂ))⁻¹ - ∑ ρ ∈ characterZeroWindow χ s.im 1,
        (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹‖ ≤ C*Real.log ((q:ℝ)*(|s.im|+2)) := by
  obtain ⟨A,hA,HA⟩ := exists_characterXi_local_zero_bound
  refine ⟨5*A+12,by positivity,?_⟩
  intro q _ hq χ hp s hl hr hL
  let z := (s+(parityExp χ:ℂ))/2
  let Y := (q:ℝ)*(|s.im|+2)
  let a := logDeriv (characterXi χ) s
  let b := logDeriv χ.LFunction s-(s+(parityExp χ:ℂ))⁻¹
  let P := ∑ ρ ∈ characterZeroWindow χ s.im 1, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*(s-(ρ:ℂ))⁻¹
  have hn := isPrimitive_ne_one hp hq
  have hq₂ : (2:ℝ)≤q := by exact_mod_cast hq
  have hq₁ : (1:ℝ)≤q := by linarith
  have hk₀ := Nat.cast_nonneg (α:=ℝ) (parityExp χ)
  have hk₁ : (parityExp χ:ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
  have hz := gamma_argument_mem_nonPoleSet_of_LFunction_ne_zero hq hL
  have hzre : z.re=(s.re+(parityExp χ:ℝ))/2 := by simp [z]
  have hz₁ : 1/4 ≤ (z+1).re := by rw [add_re,one_re,hzre]; linarith
  have hz₂ : 1 ≤ (z+1+1).re := by rw [add_re,one_re]; linarith
  have hzn : 1/4 ≤ ‖z+1‖ := hz₁.trans (Complex.re_le_norm _)
  have hzi : ‖(z+1)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/4) hzn
  have hsize : ‖z+1+1‖ ≤ Y := by
    have h₁ := norm_add_le (z+1) (1:ℂ)
    have h₂ := norm_add_le z (1:ℂ)
    have h₃ := norm_add_le s (parityExp χ:ℂ)
    have h₄ := Complex.norm_le_abs_re_add_abs_im s
    have hr₃ : |s.re|≤3 := abs_le.mpr ⟨by linarith,hr⟩
    rw [norm_one] at h₁ h₂
    rw [Complex.norm_natCast] at h₃
    rw [show ‖z‖=‖s+(parityExp χ:ℂ)‖/2 by simp [z]] at h₂
    dsimp only [Y]
    nlinarith only [h₁,h₂,h₃,h₄,hr₃,hk₁,abs_nonneg s.im,
      mul_le_mul_of_nonneg_right hq₂ (show 0≤|s.im|+2 by positivity)]
  have hlogψ := Real.log_le_log (zero_lt_one.trans_le (hz₂.trans (Complex.re_le_norm _))) hsize
  have hψ₂ := norm_digamma_le_log_of_one_le_re hz₂
  have hrec := digamma_add_one (mem_nonPoleSet_of_re_pos (show 0<(z+1).re by linarith))
  have hψ : ‖AnalyticTools.Gamma.digamma (z+1)‖ ≤ ‖AnalyticTools.Gamma.digamma (z+1+1)‖+‖(z+1)⁻¹‖ := by
    calc _ = ‖AnalyticTools.Gamma.digamma (z+1+1)-(z+1)⁻¹‖ := by rw [hrec,add_sub_cancel_right]
         _ ≤ _ := norm_sub_le ..
  have hG : χ.gammaFactor s ≠ 0 := by
    rw [gammaFactor_eq_pi_mul_Gamma]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (gamma_ne_zero hz)
  have hF : χ.completedLFunction s ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ (.inr (by omega)) hG]; exact mul_ne_zero hL hG
  have hX : characterXi χ s ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))) hF
  have hP := HA hq hp s hX
  change ‖a-P‖ ≤ A*(1+|s.re-2|)*Real.log Y at hP
  have hab : |s.re-2|≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hY,hqY,_⟩ := conductor_log_bounds hq (abs_nonneg s.im)
  change 1≤Real.log Y at hY
  change Real.log (q:ℝ)≤Real.log Y at hqY
  have hP' : ‖a-P‖ ≤ (5*A)*Real.log Y := hP.trans (mul_le_mul_of_nonneg_right
    (show A*(1+|s.re-2|) ≤ 5*A by nlinarith only [mul_le_mul_of_nonneg_left hab hA.le]) (zero_le_one.trans hY))
  have hD : ‖a-b‖ ≤ (Real.log (q:ℝ)+Real.log Real.pi+‖AnalyticTools.Gamma.digamma (z+1)‖)/2 := by
    change ‖logDeriv (characterXi χ) s-(logDeriv χ.LFunction s-(s+(parityExp χ:ℂ))⁻¹)‖ ≤ _
    rw [logDeriv_characterXi_sub_regularized_LFunction hn hq hL,norm_div]
    norm_num only [Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hq₁),
      abs_of_nonneg (Real.log_nonneg (show 1≤Real.pi by linarith [Real.two_le_pi]))] using
      norm_sub_le (Real.log (q:ℝ):ℂ) (Real.log Real.pi:ℂ)
  have hT := norm_sub_le (a-P) (a-b)
  rw [show a-P-(a-b)=b-P by abel] at hT
  change ‖b-P‖ ≤ (5*A+12)*Real.log Y
  nlinarith only [hT,hP',hD,hψ,hψ₂,hzi,hlogψ,hY,hqY,Real.pi_lt_four,Real.log_le_sub_one_of_pos Real.pi_pos]

end AnalyticNumberTheory.DirichletLFunctions
