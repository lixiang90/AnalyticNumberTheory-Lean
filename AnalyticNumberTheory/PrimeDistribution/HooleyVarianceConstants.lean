import AnalyticNumberTheory.PrimeDistribution.HooleyVarianceInterval
import AnalyticNumberTheory.DivisorProblems.LargeModulusTotients
import AnalyticNumberTheory.DivisorProblems.QuadraticTotientAsymptotic

/-! # The two secondary constants in Hooley's variance -/

noncomputable section
open Finset Real AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.PrimeDistribution

/-- The coefficient of x² in the variance summed up to x. The term −1
comes from the diagonal x log x − x. -/
def hooleyTotalVarianceConstant : ℝ := reciprocalTotientConstant - 3*reciprocalTotientMass/2 - 1

/-- The coefficient of Qx in the variance summed up to Q. -/
def hooleyModulusVarianceConstant : ℝ := -(1 + quadraticTotientSecondaryConstant)

/-- The signed secondary coefficient in the total variance is negative. -/
theorem hooleyTotalVarianceConstant_neg : hooleyTotalVarianceConstant < 0 := by
  unfold hooleyTotalVarianceConstant
  linarith only [quadraticReciprocalTotient_constant_neg]

/-- Hooley's two-term interval asymptotic. The power error comes from the
quadratic inverse-totient mean, while the remaining error saves every power
of log x uniformly in the large-modulus range. -/
theorem hooley_variance_interval_asymptotic (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C > 0, ∀ {x Q : ℝ}, 3 ≤ x → 1 ≤ Q → Q ≤ x → x/(log x)^b ≤ Q →
      |thetaVarianceSum x x - thetaVarianceSum x Q -
        (x^2*log x + hooleyTotalVarianceConstant*x^2 -
          (Q*x*log Q + hooleyModulusVarianceConstant*Q*x))| ≤
        C*(Q^(5/4 : ℝ)*x^(3/4 : ℝ) + x^2/(log x)^a) := by
  obtain ⟨D,hD,HD⟩ := hooley_variance_interval_reduction a hb
  obtain ⟨K,hK,HK⟩ := abs_sum_inv_totient_large_interval a b
  obtain ⟨H,hH,HH⟩ := abs_quadraticReciprocalTotientSum_expansion
  refine ⟨D+K+H, by positivity, ?_⟩
  intro x Q hx hQ hQx hlow
  have hx₀ : 0 < x := by linarith
  have hQ₀ := zero_lt_one.trans_le hQ
  let y := x/Q
  let A := reciprocalTotientMass
  let B := reciprocalTotientConstant - 3*A/2
  let c := quadraticTotientSecondaryConstant
  let T := ∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, (q.totient : ℝ)⁻¹
  let M := (x-Q)*(x*log x-x)
  let U := quadraticReciprocalTotientSum y
  let V := thetaVarianceSum x x - thetaVarianceSum x Q
  let E := x^2/(log x)^a
  let R := Q^(5/4 : ℝ)*x^(3/4 : ℝ)
  have hE : 0 ≤ E := div_nonneg (sq_nonneg _) (rpow_nonneg (log_nonneg (by linarith)) _)
  have hR : 0 ≤ R := mul_nonneg (rpow_nonneg hQ₀.le _) (rpow_nonneg hx₀.le _)
  have hy := div_pos hx₀ hQ₀
  have hpower : x^2*y^(-(5/4) : ℝ) = R := by
    have hp : x^2*(x^(5/4 : ℝ))⁻¹ = x^(3/4 : ℝ) := by
      rw [← div_eq_mul_inv, ← rpow_two, ← rpow_sub hx₀]
      norm_num
    dsimp only [y,R]
    rw [div_rpow hx₀.le hQ₀.le, rpow_neg hx₀.le, rpow_neg hQ₀.le, div_inv_eq_mul,
      ← mul_assoc, hp, mul_comm]
  have scale {u e : ℝ} (he : |u| ≤ e) : |x^2*u| ≤ x^2*e := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have h₁ := HD hx hQ hQx hlow
  rw [mul_div_assoc] at h₁
  change |V-(M+x^2*U-x^2*T)| ≤ D*E at h₁
  have h₂ := scale (HK hx hQ hQx hlow)
  change |x^2*(T-A*log y)| ≤ x^2*(K/(log x)^a) at h₂
  rw [show x^2*(K/(log x)^a)=K*E by dsimp only [E]; ring] at h₂
  have h₃ := scale (HH hy)
  change |x^2*(U-A*log y-B-(log y+c)/y)| ≤ x^2*(H*y^(-(5/4) : ℝ)) at h₃
  rw [mul_left_comm, hpower] at h₃
  have hm : x^2*log x + hooleyTotalVarianceConstant*x^2 -
      (Q*x*log Q + hooleyModulusVarianceConstant*Q*x) =
      M+x^2*(A*log y+B+(log y+c)/y)-x^2*(A*log y) := by
    dsimp only [hooleyTotalVarianceConstant,hooleyModulusVarianceConstant,M,A,B,c,y]
    rw [log_div hx₀.ne' hQ₀.ne']
    field_simp
    <;> ring
  rw [hm]
  change |V-(M+_ - _)| ≤ (D+K+H)*(R+E)
  apply le_trans (b := D*E+K*E+H*R)
  · rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  · nlinarith only [mul_nonneg (add_pos hD hK).le hR, mul_nonneg hH.le hE]

end AnalyticNumberTheory.PrimeDistribution
