import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovSmallConductors

/-! # The prime number theorem at all endpoints with a logarithmic loss -/

noncomputable section

namespace AnalyticNumberTheory.PrimeDistribution

/-- The ordinary θ remainder, the primes dividing a modulus up to x, and the
fixed lower endpoint can all be bounded by x/(log x)^A uniformly in 1 ≤ y ≤ x. -/
theorem theta_remainder_add_log_uniform (A : ℝ) :
    ∃ C > 0, ∀ {x y : ℝ}, 3 ≤ x → 1 ≤ y → y ≤ x →
      |Chebyshev.theta y-y|+Real.log x+1 ≤ C*x/(Real.log x)^A := by
  obtain ⟨b,B,hb,hB,H⟩ := abs_psi_sub_id_uniform_exp
  obtain ⟨K,hK,HK⟩ := log_rpow_mul_exp_neg_sqrt_log_le A hb
  let P := (Real.log 4+4)*3
  let G := Real.exp (b^2/2)
  let M := B+(P+3)*G
  have hP : 0 < P := by dsimp [P]; positivity
  have hG : 0 < G := Real.exp_pos _
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M*K,by positivity,?_⟩
  intro x y hx hy hyx
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).mpr (Real.exp_one_lt_three.le.trans hx)
  let E := x*Real.exp (-b*Real.sqrt (Real.log x))
  have hroot : Real.sqrt x ≤ G*E := (sqrt_le_exp_sqrtLog_error hx₁ b).trans_eq (mul_assoc ..)
  have hlog : Real.log x ≤ 2*Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    linarith only [Real.log_le_rpow_div hx₀.le (by norm_num : (0:ℝ)<1/2)]
  have hp := (abs_psi_sub_theta_le_mul_sqrt y).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) hP.le)
  rw [abs_sub_comm] at hp
  have hr := (abs_sub_le (Chebyshev.theta y) (Chebyshev.psi y) y).trans
    (add_le_add hp ((H (by linarith) hy hyx).trans_eq (mul_assoc ..)))
  have he : |Chebyshev.theta y-y|+Real.log x+1 ≤ M*E := by
    change |Chebyshev.theta y-y| ≤ P*Real.sqrt x+B*E at hr
    dsimp only [M]
    linarith only [hr,hlog,Real.one_le_sqrt.mpr hx₁,mul_le_mul_of_nonneg_left hroot (show 0 ≤ P+3 by linarith)]
  have hpL : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (by linarith) _
  apply he.trans
  apply (le_div_iff₀ hpL).mpr
  calc
    _ = M*x*((Real.log x)^A*Real.exp (-b*Real.sqrt (Real.log x))) := by dsimp only [E]; ring
    _ ≤ M*x*K := mul_le_mul_of_nonneg_left (HK hL) (mul_nonneg hM.le hx₀.le)
    _ = _ := by ring

end AnalyticNumberTheory.PrimeDistribution
