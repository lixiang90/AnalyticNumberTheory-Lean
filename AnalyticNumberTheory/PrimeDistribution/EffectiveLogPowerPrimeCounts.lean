import AnalyticNumberTheory.PrimeDistribution.EffectiveLogPowerProgressions
import AnalyticNumberTheory.PrimeDistribution.ProgressionLogWeightRemoval

/-! # Effective prime counting in the logarithmic modulus range -/

noncomputable section

open Set

namespace AnalyticNumberTheory.PrimeDistribution

/-- The ordinary prime count in every reduced class modulo q ≤ (log x)^(2-ε)
differs from Li(x)/φ(q) by O(x exp(-c(log x)^(ε/3))). The constants follow from
the Page estimate and an explicit arithmetic real-zero gap. -/
theorem effective_logPower_piAP {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {x : ℝ} {q a : ℕ} [NeZero q],
      2 ≤ x → (q : ℝ) ≤ (Real.log x)^(2-ε) → a.Coprime q →
      |piAP x q a - logIntegral x/q.totient| ≤ C*x*Real.exp (-c*(Real.log x)^(ε/3)) := by
  obtain ⟨c,C,hc,hc₁,hC,H⟩ := effective_logPower_psiAP_thetaAP hε hε'
  have h₂ := Real.log_pos one_lt_two
  refine ⟨c,(C+2)/Real.log 2,hc,by positivity,?_⟩
  intro x q a _ hx hq ha
  let L := Real.log x
  let E := x*Real.exp (-c*L^(ε/3))
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := one_le_of_logPower_modulus (Real.log_nonneg (by linarith : 1 ≤ x))
    (by linarith : 0 < 2-ε) hq
  have hpow : L^(ε/3) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by linarith : ε/3 ≤ 1)
  have hE : 1 ≤ E := by
    have h := (mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hL) _) hc₁).trans hpow
    calc
      _ ≤ Real.exp (L+(-c*L^(ε/3))) := Real.one_le_exp (by linarith only [h])
      _ = E := by rw [Real.exp_add,show Real.exp L=x from Real.exp_log hx₀]
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have hθ (t : ℝ) (ht : t ∈ Icc 2 x) : |thetaAP t q a-t/q.totient| ≤ C*E := by
    simpa only [E,L,mul_assoc] using (H hx hq ha (by linarith [ht.1] : 1 ≤ t) ht.2).2
  have hpi := abs_piAP_sub_logIntegral_of_uniform_theta hx q a hθ
  calc
    _ ≤ (C*E+2/(q.totient : ℝ))/Real.log 2 := hpi
    _ ≤ (C*E+2*E)/Real.log 2 := div_le_div_of_nonneg_right
      (add_le_add le_rfl ((div_le_self (by norm_num) hφ).trans (by linarith))) h₂.le
    _ = _ := by dsimp [E,L]; ring

end AnalyticNumberTheory.PrimeDistribution
