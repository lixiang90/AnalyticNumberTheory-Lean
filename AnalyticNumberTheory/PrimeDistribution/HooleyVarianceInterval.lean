import AnalyticNumberTheory.PrimeDistribution.BarbanPrimePairReduction
import AnalyticNumberTheory.PrimeDistribution.HooleyPrimePairTail
import AnalyticNumberTheory.DivisorProblems.QuadraticReciprocalTotients

/-! # Hooley's variance on an interval of large moduli -/

noncomputable section

open Finset Real AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.PrimeDistribution

/-- The accumulated prime-weighted variance over the moduli up to the real endpoint Q. -/
def thetaVarianceSum (x Q : ℝ) : ℝ := ∑ q ∈ Icc 1 ⌊Q⌋₊, thetaProgressionVariance x q

/-- Each squared deviation contributes nonnegatively to the accumulated variance. -/
theorem thetaVarianceSum_nonneg (x Q : ℝ) : 0 ≤ thetaVarianceSum x Q :=
  sum_nonneg (fun q _ => sum_nonneg (fun a _ => sq_nonneg _))

/-- The variance increases as more moduli are included. -/
theorem thetaVarianceSum_mono (x : ℝ) : Monotone (thetaVarianceSum x) := by
  intro Q V hQV
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hQV))
  intro q _ _
  exact sum_nonneg (fun a _ => sq_nonneg _)

/-- The difference of the two accumulated variances includes exactly the
moduli in the half-open interval (Q,V]. -/
theorem thetaVarianceSum_sub {Q V : ℝ} (hQV : Q ≤ V) (x : ℝ) :
    thetaVarianceSum x V-thetaVarianceSum x Q =
      ∑ q ∈ Ioc ⌊Q⌋₊ ⌊V⌋₊, thetaProgressionVariance x q := by
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  symm
  simpa only [thetaVarianceSum, ← Icc_add_one_left_eq_Ioc, zero_add] using
    sum_Ioc_consecutive (thetaProgressionVariance x) (Nat.zero_le ⌊Q⌋₊) (Nat.floor_mono hQV)

/-- Hooley's large-modulus variance as the sum of a diagonal, a quadratic
inverse-totient mean and the centering term. The remainder saves every power
of log x, uniformly for x/(log x)^b ≤ Q ≤ x with Q ≥ 1. -/
theorem hooley_variance_interval_reduction (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C > 0, ∀ {x Q : ℝ}, 3 ≤ x → 1 ≤ Q → Q ≤ x → x/(log x)^b ≤ Q →
      |(thetaVarianceSum x x - thetaVarianceSum x Q) -
        ((x-Q)*(x*log x-x) + x^2*quadraticReciprocalTotientSum (x/Q) -
          x^2*∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, (q.totient : ℝ)⁻¹)| ≤ C*x^2/(log x)^a := by
  obtain ⟨K,hK,HK⟩ := barban_theta_interval_decomposition a
  obtain ⟨D,hD,HD⟩ := hooley_prime_pair_tail a hb
  refine ⟨2*K+D, by positivity, ?_⟩
  intro x Q hx hQ hQx hlow
  let S := Ioc ⌊Q⌋₊ ⌊x⌋₊
  let J := ∑ q ∈ S, congruentPrimePairSum x q
  let H := ∑ q ∈ S, thetaProgressionSquareSum x q
  let T := ∑ q ∈ S, (q.totient : ℝ)⁻¹
  let V := ∑ q ∈ S, thetaProgressionVariance x q
  let M := (x-Q)*(x*log x-x)
  let U := quadraticReciprocalTotientSum (x/Q)
  let E := x^2/(log x)^a
  obtain ⟨h₁,h₂⟩ := HK hx (zero_le_one.trans hQ) hQx le_rfl
  have h₃ := HD hx hQ hQx hlow
  have hU : U = ∑ l ∈ Icc 1 ⌊x/Q⌋₊, (1-(l : ℝ)*Q/x)^2/(l.totient : ℝ) := by
    unfold U quadraticReciprocalTotientSum
    simp only [div_div_eq_mul_div]
  rw [← hU] at h₃
  rw [thetaVarianceSum_sub hQx, mul_div_assoc]
  change |V-(M+x^2*U-x^2*T)| ≤ (2*K+D)*E
  change |V-(H-x^2*T)| ≤ K*x^2/(log x)^a at h₁
  change |H-(M+J)| ≤ K*x^2/(log x)^a at h₂
  change |J-x^2*U| ≤ D*x^2/(log x)^a at h₃
  rw [mul_div_assoc] at h₁ h₂ h₃
  change |V-(H-x^2*T)| ≤ K*E at h₁
  change |H-(M+J)| ≤ K*E at h₂
  change |J-x^2*U| ≤ D*E at h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end AnalyticNumberTheory.PrimeDistribution
