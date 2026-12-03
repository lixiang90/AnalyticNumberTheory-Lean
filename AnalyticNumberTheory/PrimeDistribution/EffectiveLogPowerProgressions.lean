import AnalyticNumberTheory.PrimeDistribution.EffectiveLogPowerCharacterSums
import AnalyticNumberTheory.PrimeDistribution.PageProgressions
import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm

/-! # Effective prime distribution up to logarithmically small moduli -/

noncomputable section

open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- For every modulus up to (log x)^(2-ε), the inclusive ψ and θ counts
in each reduced class have the same effective exponential bound. One choice
of constants controls all partial endpoints 1 ≤ y ≤ x simultaneously. -/
theorem effective_logPower_psiAP_thetaAP {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ {x y : ℝ} {q a : ℕ} [NeZero q],
      2 ≤ x → (q : ℝ) ≤ (Real.log x)^(2-ε) → a.Coprime q → 1 ≤ y → y ≤ x →
      let R := C*x*Real.exp (-c*(Real.log x)^(ε/3))
      |psiAP y q a - y/q.totient| ≤ R ∧ |thetaAP y q a - y/q.totient| ≤ R := by
  obtain ⟨κ,hκ,hκ',HK⟩ := effective_logPower_nonprincipal_psi
  obtain ⟨D,hD,HD⟩ := HK hε hε'
  obtain ⟨b,A,hb,hA,HA⟩ := abs_psi_sub_id_uniform_exp
  let k := min (κ/2) (logPowerConductorGapConstant ε)
  let c := min b k
  let G := Real.exp (b^2/2)
  let P := (Real.log 4+4)*3
  let S := A + (16/Real.log 2)*G + D
  let C := S+P*G
  have hk : 0 < k := lt_min (by positivity) (logPowerConductorGapConstant_pos hε)
  have hc : 0 < c := lt_min hb hk
  have hc₁ : c ≤ 1 := (min_le_right ..).trans ((min_le_left ..).trans (by linarith : κ/2 ≤ 1))
  have hG : 0 < G := Real.exp_pos _
  have hP : 0 < P := by dsimp [P]; positivity
  have h₂ := Real.log_pos one_lt_two
  have hC : 0 < C := by dsimp only [C,S]; positivity
  refine ⟨c,C,hc,hc₁,hC,?_⟩
  intro x y q a _ hx hq ha hy hyx R
  let L := Real.log x
  let E := x*Real.exp (-c*L^(ε/3))
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hL : 1 ≤ L := one_le_of_logPower_modulus (Real.log_nonneg hx₁)
    (by linarith : 0 < 2-ε) hq
  have hL₀ := zero_lt_one.trans_le hL
  have hqx : (q : ℝ) ≤ x := hq.trans ((logPower_le_exp hL hε.le).trans_eq (Real.exp_log hx₀))
  have hE : 0 < E := by dsimp only [E]; positivity
  have hr : L^(ε/3) ≤ Real.sqrt L := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hbe : x*Real.exp (-b*Real.sqrt L) ≤ E := by
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul (show c ≤ b from min_le_left _ _) hr (Real.rpow_nonneg hL₀.le _) hb.le
    linarith only [h]
  have hke : x*Real.exp (-k*L^(ε/3)) ≤ E := by
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show c ≤ k from min_le_right _ _) (Real.rpow_nonneg hL₀.le (ε/3))
    linarith only [h]
  have hroot : Real.sqrt x ≤ G*E := (sqrt_le_exp_sqrtLog_error hx₁ b).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hbe hG.le))
  have hnat : |Chebyshev.psi y-y| ≤ A*E := (HA hx hy hyx).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hbe hA.le))
  have hmod := (log_modulus_partial_le_sqrt hy hyx hqx).trans
    (mul_le_mul_of_nonneg_left hroot (by positivity))
  have hχ (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) : ‖psiChar y χ‖ ≤ D*E :=
    (HD hx hq hn hy hyx).trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hke hD.le))
  have hmain := abs_psiAP_sub_main_le_of_uniform_char hy (mul_nonneg hD.le hE.le) (NeZero.pos q) ha hχ
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have hψ : |psiAP y q a-y/q.totient| ≤ S*E := by
    have hnum : 0 ≤ |Chebyshev.psi y-y|+Real.log q/Real.log 2*Real.log y :=
      add_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg
        (Real.log_nonneg (by exact_mod_cast NeZero.pos q)) h₂.le) (Real.log_nonneg hy))
    have hd := div_le_self hnum hφ
    dsimp only [S]
    linarith only [hmain,hd,hnat,hmod]
  have hθ : |psiAP y q a-thetaAP y q a| ≤ P*(G*E) := (abs_psiAP_sub_thetaAP_le y q a).trans
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hyx).trans hroot) hP.le)
  have hR : R = C*E := mul_assoc ..
  rw [hR]
  constructor
  · exact hψ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hP.le hG.le)) hE.le)
  · have h := abs_sub_le (thetaAP y q a) (psiAP y q a) (y/q.totient)
    rw [abs_sub_comm (thetaAP y q a) (psiAP y q a)] at h
    exact h.trans ((add_le_add hθ hψ).trans_eq (by dsimp only [C]; ring))

end AnalyticNumberTheory.PrimeDistribution
