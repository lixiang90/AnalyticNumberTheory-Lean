import AnalyticNumberTheory.PrimeDistribution.HooleyVarianceConstants
import AnalyticNumberTheory.PrimeDistribution.LogarithmicVarianceCutoff
import AnalyticNumberTheory.PrimeDistribution.PrimeWeightedBarbanBound

/-! # Hooley's two-term variance at full and variable modulus cutoffs -/

noncomputable section
open Real

namespace AnalyticNumberTheory.PrimeDistribution

/-- A logarithmic cutoff where the power error is negligible and the
variance on every smaller initial interval is controlled by the mean bound. -/
theorem exists_hooley_initial_range (a : ℝ) :
    ∃ b > (0 : ℝ), ∃ K > 0, ∀ {x : ℝ}, 3 ≤ x → ∃ V : ℝ,
      1 ≤ V ∧ V ≤ x ∧ x/(log x)^b ≤ V ∧
      V^(5/4 : ℝ)*x^(3/4 : ℝ) ≤ K*(x^2/(log x)^a) ∧
      ∀ {Q : ℝ}, 1 ≤ Q → Q ≤ V →
        |thetaVarianceSum x Q - (Q*x*log Q + hooleyModulusVarianceConstant*Q*x)| ≤ K*(x^2/(log x)^a) := by
  obtain ⟨b,hb,K,hK,HK⟩ := exists_logarithmic_variance_cutoff a
  obtain ⟨D,hD,HD⟩ := barban_davenport_halberstam_theta hb
  let c := hooleyModulusVarianceConstant
  let M := D+1+|c|
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hD,abs_nonneg c]
  refine ⟨b,hb,M*K,by positivity,?_⟩
  intro x hx
  obtain ⟨V,hV,hVx,hlow,hcut⟩ := HK hx
  have hx₀ : 0 < x := by linarith
  have hV₀ := zero_lt_one.trans_le hV
  have hL := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hx)
  let E := x^2/(log x)^a
  let W := x*V*log x
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hx₀.le hV₀.le) (zero_le_one.trans hL)
  have hfinal : M*W ≤ M*K*E := (mul_le_mul_of_nonneg_left hcut (zero_le_one.trans hM)).trans_eq (by ring)
  refine ⟨V,hV,hVx,hlow,?_,?_⟩
  · apply (hooley_power_error_le hV₀ hVx).trans
    calc
      V*x ≤ W := by rw [mul_comm]; exact le_mul_of_one_le_right (mul_nonneg hx₀.le hV₀.le) hL
      _ ≤ M*W := le_mul_of_one_le_left hW hM
      _ ≤ _ := hfinal
  · intro Q hQ hQV
    have hvariance := (thetaVarianceSum_mono x hQV).trans (HD hx hlow hVx)
    have hmain := abs_modulus_variance_main_le c hx hQ (hQV.trans hVx)
    have hWQ : x*Q*log x ≤ W := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQV hx₀.le) (zero_le_one.trans hL)
    have hnon : 0 ≤ 1+|c| := by positivity
    apply le_trans (b := M*W) _ hfinal
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (thetaVarianceSum_nonneg x Q)]
    apply (add_le_add hvariance (hmain.trans (mul_le_mul_of_nonneg_left hWQ hnon))).trans_eq
    dsimp only [M,W]
    ring

/-- The full prime-weighted variance is x² log x + D₁x², with a remainder
Oₐ(x²/(log x)ᵃ) for every real a. The defined coefficient D₁ is negative. -/
theorem hooley_total_variance (a : ℝ) :
    ∃ C > 0, ∀ {x : ℝ}, 3 ≤ x →
      |thetaVarianceSum x x - (x^2*log x + hooleyTotalVarianceConstant*x^2)| ≤ C*x^2/(log x)^a := by
  obtain ⟨b,hb,K,hK,HK⟩ := exists_hooley_initial_range a
  obtain ⟨D,hD,HD⟩ := hooley_variance_interval_asymptotic a hb.le
  refine ⟨D*(K+1)+K,by positivity,?_⟩
  intro x hx
  obtain ⟨V,hV,hVx,hlow,hpower,hsmall⟩ := HK hx
  let E := x^2/(log x)^a
  let total := x^2*log x + hooleyTotalVarianceConstant*x^2
  let main := V*x*log V + hooleyModulusVarianceConstant*V*x
  have h := HD hx hV hVx hlow
  have h₁ : |thetaVarianceSum x x-thetaVarianceSum x V-(total-main)| ≤ D*(K*E+E) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add hpower (le_refl E)) hD.le)
  have h₂ := hsmall hV le_rfl
  change |thetaVarianceSum x V-main| ≤ K*E at h₂
  rw [mul_div_assoc]
  change |thetaVarianceSum x x-total| ≤ (D*(K+1)+K)*E
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- Hooley's variable-modulus asymptotic for the prime-weighted variance.
Uniformly for all real 1 ≤ Q ≤ x, its main terms are Qx log Q and D₂Qx,
with remainder Oₐ(Q^(5/4)x^(3/4) + x²/(log x)ᵃ). -/
theorem hooley_variance (a : ℝ) :
    ∃ C > 0, ∀ {x Q : ℝ}, 3 ≤ x → 1 ≤ Q → Q ≤ x →
      |thetaVarianceSum x Q - (Q*x*log Q + hooleyModulusVarianceConstant*Q*x)| ≤
        C*(Q^(5/4 : ℝ)*x^(3/4 : ℝ) + x^2/(log x)^a) := by
  obtain ⟨b,hb,K,hK,HK⟩ := exists_hooley_initial_range a
  obtain ⟨D,hD,HD⟩ := hooley_variance_interval_asymptotic a hb.le
  obtain ⟨T,hT,HT⟩ := hooley_total_variance a
  refine ⟨K+D+T,by positivity,?_⟩
  intro x Q hx hQ hQx
  obtain ⟨V,hV,hVx,hlow,_,hsmall⟩ := HK hx
  let E := x^2/(log x)^a
  let R := Q^(5/4 : ℝ)*x^(3/4 : ℝ)
  let total := x^2*log x + hooleyTotalVarianceConstant*x^2
  let main := Q*x*log Q + hooleyModulusVarianceConstant*Q*x
  have hE : 0 ≤ E := div_nonneg (sq_nonneg _) (rpow_nonneg (log_nonneg (by linarith)) _)
  have hR : 0 ≤ R := mul_nonneg (rpow_nonneg (zero_le_one.trans hQ) _) (rpow_nonneg (by linarith) _)
  change |thetaVarianceSum x Q-main| ≤ (K+D+T)*(R+E)
  by_cases hQV : Q ≤ V
  · apply (hsmall hQ hQV).trans
    change K*E ≤ (K+D+T)*(R+E)
    nlinarith only [mul_nonneg (by positivity : 0 ≤ K+D+T) hR,mul_nonneg (add_pos hD hT).le hE]
  · have h₁ := HD hx hQ hQx (hlow.trans (le_of_not_ge hQV))
    have h₂ := HT hx
    rw [mul_div_assoc] at h₂
    change |thetaVarianceSum x x-thetaVarianceSum x Q-(total-main)| ≤ D*(R+E) at h₁
    change |thetaVarianceSum x x-total| ≤ T*E at h₂
    apply le_trans (b := D*(R+E)+T*E)
    · rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
    · nlinarith only [mul_nonneg (add_pos hK hT).le hR,mul_nonneg hK.le hE]

end AnalyticNumberTheory.PrimeDistribution
