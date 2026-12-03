import AnalyticNumberTheory.PrimeDistribution.PageWindowProgressions
import AnalyticNumberTheory.PrimeDistribution.PageConductorSize
import AnalyticNumberTheory.PrimeDistribution.ProgressionLogWeightRemoval

/-! # Prime counts in a fixed modulus window outside exceptional multiples -/

noncomputable section

open Set

namespace AnalyticNumberTheory.PrimeDistribution

/-- For each prescribed cutoff Q, one optional exceptional conductor suffices
for ψ, θ and π at every counting cutoff x ≥ Q. When the conductor exists,
it is at least k (log Q)^2/(log log Q)^8. All four constants are absolute. -/
theorem page_window_prime_counts :
    ∃ b c C k : ℝ, 0 < b ∧ b ≤ 1/4 ∧ 0 < c ∧ c ≤ 1/4 ∧ 0 < C ∧ 0 < k ∧
      ∀ {Q : ℝ}, 3 ≤ Q → ∃ d : ℕ,
        (d=0 ∨ ∃ χ : DirichletCharacter ℂ d, PageExceptionalCharacter Q b χ) ∧
        (d ≠ 0 → k*(Real.log Q)^2/(Real.log (Real.log Q))^8 ≤ d) ∧
        ∀ {x : ℝ}, Q ≤ x → ∀ {q a : ℕ} [NeZero q], (q : ℝ) ≤ Q → ¬d ∣ q → a.Coprime q →
          (∀ {y : ℝ}, 1 ≤ y → y ≤ x → |psiAP y q a-y/q.totient| ≤ C*pageWindowError c x Q ∧
            |thetaAP y q a-y/q.totient| ≤ C*pageWindowError c x Q) ∧
          (∀ {y : ℝ}, 2 ≤ y → y ≤ x → |piAP y q a-logIntegral y/q.totient| ≤ C*pageWindowError c x Q) := by
  obtain ⟨b,c,A,hb,hb',hc,hc',hA,HP⟩ := page_window_psiAP_thetaAP
  obtain ⟨k,hk,Hk⟩ := page_conductor_log_eighth_bound hb hb'
  let C := max A ((A+2)/Real.log 2)
  have hlog := Real.log_pos one_lt_two
  refine ⟨b,c,C,k,hb,hb',hc,hc',hA.trans_le (le_max_left ..),hk,?_⟩
  intro Q hQ
  obtain ⟨d,HD,H⟩ := HP hQ
  refine ⟨d,HD,?_,?_⟩
  · intro hd
    rcases HD with h | ⟨χ,hχ⟩
    · exact (hd h).elim
    · exact Hk hQ hχ
  intro x hQx q a _ hq hnd ha
  let E := pageWindowError c x Q
  have hE : 1 ≤ E := one_le_pageWindowError hc' (by linarith) Q
  have hA' := mul_le_mul_of_nonneg_right (show A ≤ C from le_max_left ..) (zero_le_one.trans hE)
  constructor
  · intro y hy hyx
    obtain ⟨hψ,hθ⟩ := H hQx hq hnd ha hy hyx
    exact ⟨hψ.trans hA',hθ.trans hA'⟩
  · intro y hy hyx
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
    have hθ (t : ℝ) (ht : t ∈ Icc 2 y) : |thetaAP t q a-t/q.totient| ≤ A*E :=
      (H hQx hq hnd ha (one_le_two.trans ht.1) (ht.2.trans hyx)).2
    have h₂ : 2/(q.totient : ℝ) ≤ 2*E := (div_le_self (by norm_num) hφ).trans (by linarith only [hE])
    calc
      _ ≤ (A*E+2/(q.totient : ℝ))/Real.log 2 := abs_piAP_sub_logIntegral_of_uniform_theta hy q a hθ
      _ ≤ (A*E+2*E)/Real.log 2 := div_le_div_of_nonneg_right (add_le_add le_rfl h₂) hlog.le
      _ = ((A+2)/Real.log 2)*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hE)

end AnalyticNumberTheory.PrimeDistribution
