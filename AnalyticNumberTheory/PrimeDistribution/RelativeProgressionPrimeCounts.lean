import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovSmallConductors
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-! # Siegel–Walfisz prime counts centered at the ordinary prime count -/

noncomputable section
open Real Finset
namespace AnalyticNumberTheory.PrimeDistribution

/-- The sole class modulo one recovers the inclusive prime count. -/
theorem piAP_mod_one (x : ℝ) (a : ℕ) : piAP x 1 a = primePi x := by
  rw [piAP,primeCountingAP,primePi_eq_card_primesLE,Nat.primesLE_eq_filter_Icc_one]
  simp only [Nat.modEq_one,and_true]

/-- Centering the reduced classes at π(x)/φ(q) preserves arbitrary
logarithmic savings when q is bounded by a fixed logarithmic power. -/
theorem siegelWalfisz_piAP_sub_primePi {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    ∃ C > 0, ∀ {x : ℝ} {q r : ℕ}, 3 ≤ x → 1 ≤ q → (q : ℝ) ≤ (log x)^b → r.Coprime q →
      |piAP x q r-primePi x/q.totient| ≤ C*x/(log x)^a := by
  obtain ⟨D,hD,c,hc,HD⟩ := siegelWalfisz_piAP_sub_logIntegral siegelWalfisz b hb
  obtain ⟨K,hK,HK⟩ := log_rpow_mul_exp_neg_sqrt_log_le a hc
  refine ⟨2*D*K,by positivity,?_⟩
  intro x q r hx hq hqx hr
  have hx₂ : 2 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hL := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hx)
  have hφ : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hv := HD x q r hx₂ hq hqx hr
  have hp := HD x 1 0 hx₂ le_rfl (by simpa only [Nat.cast_one] using one_le_rpow hL hb) (by simp)
  rw [piAP_mod_one,Nat.totient_one,Nat.cast_one,div_one] at hp
  let E := D*x*exp (-c*sqrt (log x))
  have hl : |logIntegral x/q.totient-primePi x/q.totient| ≤ E := by
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hφ),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hφ).trans hp
  have H := (abs_sub_le (piAP x q r) (logIntegral x/q.totient) (primePi x/q.totient)).trans (add_le_add hv hl)
  apply H.trans
  apply (le_div_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le hL) _)).mpr
  change (E+E)*(log x)^a ≤ 2*D*K*x
  dsimp only [E]
  nlinarith only [mul_le_mul_of_nonneg_left (HK hL) (mul_nonneg hD.le hx₀.le)]

end AnalyticNumberTheory.PrimeDistribution
