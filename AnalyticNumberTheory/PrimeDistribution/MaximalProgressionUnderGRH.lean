import AnalyticNumberTheory.PrimeDistribution.SingleModulusVariance
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovMaximal

/-! # Uniform maximal progression errors under the generalized Riemann hypothesis -/

noncomputable section
open Finset Real AnalyticNumberTheory.DirichletLFunctions
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- The square of a single reduced-class discrepancy is one of the
nonnegative terms in the variance, for arbitrary representatives. -/
theorem thetaAP_class_sq_le_variance (x : ℝ) {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    (thetaAP x q a-x/q.totient)^2 ≤ thetaProgressionVariance x q := by
  have hr : a%q ∈ (range q).filter (fun r => r.Coprime q) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),(ZMod.coprime_mod_iff_coprime a q).mpr ha⟩
  have he : thetaAP x q (a%q) = thetaAP x q a := by
    unfold thetaAP
    refine Finset.sum_congr (Finset.filter_congr fun n _ => ?_) (fun _ _ => rfl)
    simp only [Nat.ModEq,Nat.mod_mod]
  rw [←he]
  exact single_le_sum (f:=fun r => (thetaAP x q r-x/q.totient)^2) (fun r _ => sq_nonneg _) hr

/-- Under GRH each reduced prime class has square-root-log-squared error,
uniformly in the positive modulus. -/
theorem abs_thetaAP_sub_main_of_grh (h : GeneralizedRiemannHypothesisProp) :
    ∃ K > 0, ∀ {x : ℝ} {q a : ℕ}, 4 ≤ x → 1 ≤ q → a.Coprime q →
      |thetaAP x q a-x/q.totient| ≤ K*sqrt x*(log x)^2 := by
  obtain ⟨C,hC,variance⟩ := thetaProgressionVariance_of_grh h
  refine ⟨sqrt C,sqrt_pos.mpr hC,?_⟩
  intro x q a hx hq ha
  have : NeZero q := ⟨by omega⟩
  have hx₀ : 0 ≤ x := by linarith
  have hv := (thetaAP_class_sq_le_variance x hq ha).trans (variance hx)
  have hs : (sqrt C*sqrt x*(log x)^2)^2 = C*x*(log x)^4 := by
    rw [mul_pow,mul_pow,sq_sqrt hC.le,sq_sqrt hx₀];ring
  rw [←hs] at hv
  simpa only [sqrt_sq_eq_abs,abs_of_nonneg (show 0 ≤ sqrt C*sqrt x*(log x)^2 by positivity)]
    using sqrt_le_sqrt hv

/-- Under GRH the maximum over all endpoints and reduced classes has a
square-root-log-squared bound with one absolute constant for all positive moduli. -/
theorem maximalPsiAPError_of_grh (h : GeneralizedRiemannHypothesisProp) :
    ∃ K > 0, ∀ {x : ℝ} {q : ℕ}, 4 ≤ x → 1 ≤ q →
      maximalPsiAPError x q ≤ K*sqrt x*(log x)^2 := by
  obtain ⟨K,hK,theta⟩ := abs_thetaAP_sub_main_of_grh h
  let P := (log 4+4)*3
  let T := (log 4+5)*4
  have hP : 0<P := by dsimp only [P];positivity
  have hT : 0<T := by dsimp only [T];positivity
  refine ⟨K+P+T,by positivity,?_⟩
  intro x q hx hq
  have hx₀ : 0 ≤ x := by linarith
  have hL : 1 ≤ log x := (le_log_iff_exp_le (by linarith : 0<x)).mpr (exp_one_lt_three.le.trans (by linarith))
  have hs : 1 ≤ sqrt x := (Real.one_le_sqrt).mpr (by linarith)
  let M := sqrt x*(log x)^2
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL)
  have hM₀ := zero_le_one.trans hM
  unfold maximalPsiAPError
  apply csSup_le ((Set.nonempty_Icc.mpr hx₀).image _)
  rintro _ ⟨y,⟨hy,hyx⟩,rfl⟩
  change maxPsiAPError y q ≤ _
  rw [maxPsiAPError,dite_eq_left hq,sup'_le_iff]
  intro a ha
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [mul_assoc (K+P+T)]
  change _ ≤ (K+P+T)*M
  by_cases hy₄ : 4 ≤ y
  · have hlog : 0 ≤ log y := log_nonneg (by linarith)
    have hmono : sqrt y*(log y)^2 ≤ M := mul_le_mul (sqrt_le_sqrt hyx)
      (pow_le_pow_left₀ hlog (log_le_log (by linarith) hyx) 2) (sq_nonneg _) (sqrt_nonneg _)
    have hmain : |thetaAP y q a-y/q.totient| ≤ K*M := (theta hy₄ hq (mem_filter.mp ha).2).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hmono hK.le)
    have hsx : sqrt y ≤ M := (sqrt_le_sqrt hyx).trans (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ hL))
    have hpow : |psiAP y q a-thetaAP y q a| ≤ P*M := (abs_psiAP_sub_thetaAP_le y q a).trans (mul_le_mul_of_nonneg_left hsx hP.le)
    exact (abs_sub_le (psiAP y q a) (thetaAP y q a) _).trans
      (by linarith only [hpow,hmain,mul_nonneg hT.le hM₀])
  · have hpsi := (psiAP_le_psi y q a).trans (Chebyshev.psi_le_const_mul_self hy)
    have hb : |psiAP y q a-y/q.totient| ≤ T := by
      have upper := mul_le_mul_of_nonneg_left (le_of_not_ge hy₄) (by positivity : 0 ≤ log 4+4)
      dsimp only [T]
      exact abs_le.mpr ⟨by linarith only [psiAP_nonneg y q a,div_le_self hy hφ,le_of_not_ge hy₄,log_nonneg (by norm_num : (1:ℝ)≤4)],
        by linarith only [hpsi,upper,div_nonneg hy (zero_le_one.trans hφ)]⟩
    exact hb.trans ((le_mul_of_one_le_right hT.le hM).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hK,hP]) hM₀))

end AnalyticNumberTheory.PrimeDistribution
