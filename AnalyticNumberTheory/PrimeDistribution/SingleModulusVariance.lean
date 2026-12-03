import AnalyticNumberTheory.PrimeDistribution.CenteredCharacterSumsUnderGRH
import AnalyticNumberTheory.PrimeDistribution.PrimeWeightedBarbanBound
import AnalyticNumberTheory.PrimeDistribution.SparseModulusVariance

/-! # A single-modulus variance theorem under the generalized Riemann hypothesis -/

noncomputable section
open scoped Classical
open Finset Real AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- Parseval transfers a common bound for the centered Fourier coefficients
to the variance without a factor depending on the modulus. -/
theorem progressionVariance_le_of_character_bound {q : ℕ} [NeZero q] (x m B : ℝ)
    (h : ∀ χ : DirichletCharacter ℂ q, ‖psiChar x χ-(if χ = 1 then (m : ℂ) else 0)‖ ≤ B) :
    progressionVariance x m q ≤ B^2 := by
  classical
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  rw [progressionVariance_eq_character_mean]
  have H := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ q))) (fun χ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h χ) 2)
  rw [sum_const,card_univ,card_dirichletCharacter_eq_totient,nsmul_eq_mul] at H
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hφ.le)).trans_eq (by field_simp)

/-- Under GRH the prime variance for each fixed modulus is O(x log⁴ x),
with a single absolute constant for all positive moduli. The sparse range
q ≥ x already has the stronger unconditional O(x log x) bound. -/
theorem thetaProgressionVariance_of_grh (h : GeneralizedRiemannHypothesisProp) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] {x : ℝ}, 4 ≤ x →
      thetaProgressionVariance x q ≤ C*x*(log x)^4 := by
  obtain ⟨K,hK,HK⟩ := centered_psi_character_of_grh h
  obtain ⟨D,hD,HD⟩ := thetaProgressionVariance_sparse
  let P := ((log 4+4)*3)^2
  have hP : 0 ≤ P := sq_nonneg _
  let M := 2*K^2+2*P
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨max M D,hM.trans_le (le_max_left ..),?_⟩
  intro q _ x hx
  let L := log x
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans (by linarith))
  have hL₀ := zero_lt_one.trans_le hL
  have extend (d : ℝ) (hd : d ≤ max M D) : d*x*L^4 ≤ max M D*x*L^4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hx₀.le) (pow_nonneg hL₀.le _)
  by_cases hqx : (q : ℝ) ≤ x
  · have hv := progressionVariance_le_of_character_bound x x (K*sqrt x*L^2) (fun χ => HK χ hx hqx)
    rw [progressionVariance_eq_sum_coprime] at hv
    have hφ := thetaProgressionVariance_le_psi_mean hx₀.le (NeZero.pos q)
    have hs : (K*sqrt x*L^2)^2 = K^2*x*L^4 := by rw [mul_pow,mul_pow,sq_sqrt hx₀.le]; ring
    rw [hs] at hv
    apply le_trans _ (extend M (le_max_left ..))
    apply hφ.trans
    change 2*_+2*P*x ≤ M*x*L^4
    have he := le_mul_of_one_le_right (mul_nonneg hP hx₀.le) (one_le_pow₀ hL (n := 4))
    dsimp only [M]
    linarith only [hv,he]
  · apply (HD (by linarith) (le_of_not_ge hqx)).trans (le_trans _ (extend D (le_max_right ..)))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD.le hx₀.le)
    change L ≤ L^4
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 4)

end AnalyticNumberTheory.PrimeDistribution
