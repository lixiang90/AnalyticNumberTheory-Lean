import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurin

/-! # The all-order Euler–Maclaurin expansion for Riemann zeta -/

noncomputable section
open Set Complex Real Finset MeasureTheory HurwitzZeta
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- Moving the integration variable by one period changes the shift-one remainder
at x-1 into the ordinary remainder at x. -/
theorem hurwitzBernoulliRemainder_one (k : ℕ) (x : ℝ) (s : ℂ) :
    hurwitzBernoulliRemainder k 1 (x-1) s=hurwitzBernoulliRemainder k 0 x s := by
  have hmp : MeasurePreserving (fun t : ℝ => t-1) volume volume := measurePreserving_sub_right volume 1
  have he := hmp.setIntegral_preimage_emb (measurableEmbedding_subRight 1)
    (hurwitzBernoulliIntegrand (k+1) 1 s) (Set.Ioi (x-1))
  have hset : (fun t : ℝ => t-1) ⁻¹' Set.Ioi (x-1)=Set.Ioi x := by ext t;simp
  have hfun (t : ℝ) : hurwitzBernoulliIntegrand (k+1) 1 s (t-1)=hurwitzBernoulliIntegrand (k+1) 0 s t := by
    rw [hurwitzBernoulliIntegrand,hurwitzBernoulliIntegrand,(bernoulliKernel_periodic _).sub_eq,sub_add_cancel,add_zero]
  rw [hset] at he
  simp_rw [hfun] at he
  rw [hurwitzBernoulliRemainder,hurwitzBernoulliRemainder,(bernoulliKernel_periodic _).sub_eq,
    sub_add_cancel,add_zero,he]

/-- Riemann's all-order formula with any real x ≥ 1 and an inclusive Dirichlet polynomial.
Order k gives continuation to Re s > -k with the explicit improper Bernoulli remainder. -/
theorem riemannZeta_eulerMaclaurin_all_orders {x : ℝ} (hx : 1≤x) {k : ℕ} (hk : 1≤k)
    {s : ℂ} (hs : -(k:ℝ)<s.re) (h₁ : s≠1) :
    riemannZeta s=(∑ n ∈ range ⌊x⌋₊,((n:ℂ)+1)^(-s))+(x:ℂ)^(1-s)/(s-1)+
      (∑ j ∈ range k,hurwitzEulerMaclaurinTerm j 0 x s)-
      (ascPochhammer ℂ k).eval s*hurwitzBernoulliRemainder k 0 x s := by
  have H := hurwitzZeta_eulerMaclaurin_all_orders (a:=1) (x:=x-1) ⟨zero_lt_one,le_rfl⟩ (sub_nonneg.mpr hx) hk hs h₁
  have hn : 1≤⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)
  have hterm (j : ℕ) : hurwitzEulerMaclaurinTerm j 1 (x-1) s=hurwitzEulerMaclaurinTerm j 0 x s := by
    rw [hurwitzEulerMaclaurinTerm,hurwitzEulerMaclaurinTerm,(bernoulliKernel_periodic _).sub_eq,sub_add_cancel,add_zero]
  rw [AddCircle.coe_period,hurwitzZeta_zero,hurwitzEulerMaclaurinExpansion,Nat.floor_sub_one,
    ←Nat.range_eq_Icc_zero_sub_one _ (by omega),sub_add_cancel,hurwitzBernoulliRemainder_one] at H
  simpa only [hterm,Complex.ofReal_one] using H

end AnalyticNumberTheory.RiemannZeta
