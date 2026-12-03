import AnalyticNumberTheory.PrimeDistribution.MaximalProgressionUnderGRH
import AnalyticNumberTheory.PrimeDistribution.MaximalChebyshevTransfer

/-! # A logarithmic cutoff exponent A+2 for maximal progression means under GRH -/

noncomputable section
open Finset Real AnalyticNumberTheory.DirichletLFunctions
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- Under GRH the maximal Chebyshev progression mean has logarithmic
saving A for levels up to sqrt(x)/(log x)^(A+2), for every real A. -/
theorem bombieriVinogradov_maximal_psi_of_grh (h : GeneralizedRiemannHypothesisProp)
    (A : ℝ) :
    ∃ C > 0, ∀ {x Q : ℝ}, 4 ≤ x → 1 ≤ Q → Q ≤ sqrt x/(log x)^(A+2) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPsiAPError x q) ≤ C*x/(log x)^A := by
  obtain ⟨C,hC,row⟩ := maximalPsiAPError_of_grh h
  refine ⟨C,hC,?_⟩
  intro x Q hx hQ hlevel
  have hx₀ : 0 ≤ x := by linarith
  have hL := log_pos (by linarith : 1<x)
  have hrow := sum_le_sum (s:=Icc 1 ⌊Q⌋₊) (fun q hq => row hx (mem_Icc.mp hq).1)
  have hcard : ((Icc 1 ⌊Q⌋₊).card : ℝ) = ⌊Q⌋₊ := by simp [Nat.card_Icc]
  rw [sum_const,nsmul_eq_mul,hcard] at hrow
  apply hrow.trans ((mul_le_mul_of_nonneg_right ((Nat.floor_le (by linarith : 0≤Q)).trans hlevel)
    (show 0≤C*sqrt x*(log x)^2 by positivity)).trans_eq ?_)
  rw [Real.rpow_add hL,Real.rpow_two]
  calc
    sqrt x/((log x)^A*(log x)^2)*(C*sqrt x*(log x)^2) = C*(sqrt x)^2/(log x)^A := by
      field_simp [(rpow_pos_of_pos hL A).ne',hL.ne']
    _ = _ := by rw [sq_sqrt hx₀]

/-- Under GRH the same explicit cutoff works for the maximal first
Chebyshev function in reduced residue classes. -/
theorem bombieriVinogradov_maximal_theta_of_grh (h : GeneralizedRiemannHypothesisProp)
    (A : ℝ) :
    ∃ C > 0, ∀ {x Q : ℝ}, 4 ≤ x → 1 ≤ Q → Q ≤ sqrt x/(log x)^(A+2) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalThetaAPError x q) ≤ C*x/(log x)^A :=
  maximal_mean_transfer_at_real_level (by linarith) (by positivity)
    (fun {x} hx {q} hq => maximalThetaAPError_le_maximalPsi_add_sqrt hx hq)
    (bombieriVinogradov_maximal_psi_of_grh h A)

/-- Under GRH prime counts centered at the logarithmic integral have a
maximal mean with the same saving and the same cutoff. -/
theorem bombieriVinogradov_maximal_pi_of_grh (h : GeneralizedRiemannHypothesisProp)
    (A : ℝ) :
    ∃ C > 0, ∀ {x Q : ℝ}, 4 ≤ x → 1 ≤ Q → Q ≤ sqrt x/(log x)^(A+2) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, maximalPiAPError x q) ≤ C*x/(log x)^A :=
  maximal_mean_transfer_at_real_level (by linarith) (by positivity)
    (fun {x} hx {q} hq => maximalPiAPError_le_maximalPsi_add_sqrt hx hq)
    (bombieriVinogradov_maximal_psi_of_grh h A)

end AnalyticNumberTheory.PrimeDistribution
