import AnalyticNumberTheory.DirichletLFunctions.LogPowerConductorGap
import AnalyticNumberTheory.PrimeDistribution.LogPowerPageRange
import AnalyticNumberTheory.PrimeDistribution.PageExceptionalExplicitFormula

/-! # Effective cancellation for characters of logarithmically small modulus -/

noncomputable section

open Complex
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- For q ≤ (log x)^(2-ε) the arithmetic gap absorbs the exceptional real zero.
The displayed rate is the smaller of a Page constant and the explicit conductor
gap coefficient. It controls all real endpoints from one to x simultaneously. -/
theorem effective_logPower_nonprincipal_psi :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/2 → ∃ C : ℝ, 0 < C ∧
      ∀ {x y : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      2 ≤ x → (q : ℝ) ≤ (Real.log x)^(2-ε) → χ ≠ 1 → 1 ≤ y → y ≤ x →
      ‖psiChar y χ‖ ≤ C*x*Real.exp (-(min (κ/2) (logPowerConductorGapConstant ε))*(Real.log x)^(ε/3)) := by
  obtain ⟨κ,A,hκ,hκ',hA,H⟩ := page_psi_exceptional_explicit
  refine ⟨κ,hκ,hκ',?_⟩
  intro ε hε hε'
  let c := min (κ/2) (logPowerConductorGapConstant ε)
  let M := max 1 ((8/κ)^4)
  let K := Real.log 4+4
  let B := K*Real.exp (c*M^(ε/3))
  have hc : 0 < c := lt_min (by positivity) (logPowerConductorGapConstant_pos hε)
  have hM : 1 ≤ M := le_max_left _ _
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max (A+2) B, (by linarith : 0 < A+2).trans_le (le_max_left _ _),?_⟩
  intro x y q _ χ hx hq hn hy hyx
  let L := Real.log x
  let E := x*Real.exp (-c*L^(ε/3))
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hL₀ : 0 < L := Real.log_pos hx₁
  have hE : 0 < E := by dsimp [E]; positivity
  change ‖psiChar y χ‖ ≤ max (A+2) B*x*Real.exp (-c*L^(ε/3))
  rw [mul_assoc]
  change _ ≤ max (A+2) B*E
  by_cases hML : M ≤ L
  · have hL := hM.trans hML
    have hqP := hq.trans (logPower_le_page_range hL hκ hε.le ((le_max_right ..).trans hML))
    obtain ⟨e,He⟩ := H hx
    have hrad : L^(ε/3) ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have hrate := mul_le_mul (show c ≤ κ/2 from min_le_left _ _) hrad
      (Real.rpow_nonneg hL₀.le _) (by positivity)
    have hnorm : A*x*Real.exp (-(κ/2)*Real.sqrt L) ≤ A*E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hrate])) hx₀.le) hA.le
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)
    rcases He hqP hn with hgood | ⟨_,β,hβ,hβ',hr,hz,_,hb⟩
    · exact ((hgood hy hyx).trans hnorm).trans (mul_le_mul_of_nonneg_right (by linarith) hE.le)
    · have hβ₀ : 0 < β := by linarith
      let V := (y^β-1)/β
      have hV : 0 ≤ V := div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hy hβ₀.le)) hβ₀.le
      have hxy := Real.rpow_le_rpow (zero_le_one.trans hy) hyx hβ₀.le
      have hxβ : x^β ≤ E := (rpow_real_zero_le_logPower hr hn hβ₀ hz hx₀ hL hε hq).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have h := mul_le_mul_of_nonneg_right (show c ≤ logPowerConductorGapConstant ε from min_le_right _ _)
            (Real.rpow_nonneg hL₀.le (ε/3))
          linarith only [h])) hx₀.le)
      have hins : 1 ≤ 2*β := by linarith
      have hVE : V ≤ 2*E := (div_le_iff₀ hβ₀).mpr (by
        nlinarith only [hxy,hxβ,mul_le_mul_of_nonneg_left hins hE.le])
      have HV := (hb hy hyx).trans hnorm
      change ‖psiChar y χ+(V : ℂ)‖ ≤ A*E at HV
      have htri := norm_sub_le (psiChar y χ+(V : ℂ)) (V : ℂ)
      rw [add_sub_cancel_right,Complex.norm_of_nonneg hV] at htri
      linarith only [htri,HV,hVE]
  · have hL := le_of_not_ge hML
    have hpow := Real.rpow_le_rpow hL₀.le hL (by linarith : 0 ≤ ε/3)
    have hfac := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hc.le)
    have hcancel : Real.exp (c*L^(ε/3))*E = x := by
      dsimp only [E]
      rw [neg_mul,Real.exp_neg]
      field_simp
    calc
      _ ≤ K*y := norm_psiChar_le_const_mul_self (zero_le_one.trans hy) χ
      _ ≤ K*x := mul_le_mul_of_nonneg_left hyx hK.le
      _ = (K*Real.exp (c*L^(ε/3)))*E := by rw [mul_assoc,hcancel]
      _ ≤ B*E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hK.le) hE.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le

end AnalyticNumberTheory.PrimeDistribution
