import AnalyticNumberTheory.AnalyticTools.Summation.ComplexEulerMaclaurin
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Second-order Euler–Maclaurin summation on the positive half-line -/

noncomputable section
open Complex Finset Set Filter MeasureTheory
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Second-order Euler–Maclaurin summation including both integer endpoints,
with the second periodic Bernoulli function in the remainder. -/
theorem sum_range_eulerMaclaurin_two {f f' f'' : ℝ→ℂ} (N : ℕ)
    (hf : ∀ t∈Set.Icc (0:ℝ) N,HasDerivAt f (f' t) t)
    (hf' : ∀ t∈Set.Icc (0:ℝ) N,HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Set.Icc (0:ℝ) N)) :
    ∑ n∈range (N+1),f n=(∫ t in (0:ℝ)..N,f t)+(f N+f 0)/2+
      (bernoulliKernel 2 0:ℂ)*(f' N-f' 0)-∫ t in (0:ℝ)..N,(bernoulliKernel 2 t:ℂ)*f'' t := by
  have hN := Nat.cast_nonneg (α:=ℝ) N
  have H := euler_maclaurin_Ioc_real_complex le_rfl hN hf
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
  have hB := integral_bernoulliKernel_mul_complex (j:=1) (by decide) hN hf' hc
  have h₂ : bernoulliKernel 2 (N:ℝ)=bernoulliKernel 2 0 := by simp [bernoulliKernel,periodicBernoulli]
  have h₁ : sawtooth 0= -1/2 := by norm_num [sawtooth]
  simp only [bernoulliKernel_one,one_add_one_eq_two,h₂] at hB
  simp only [Nat.floor_zero,Nat.floor_natCast,sawtooth_natCast,h₁] at H
  have he : range (N+1)=insert 0 (Finset.Ioc 0 N) := by ext k;simp
  rw [he,sum_insert (by simp),Nat.cast_zero,H,hB]
  push_cast;ring

/-- For a summable sequence sampled from a smooth integrable function, the
sum minus its integral is given by two endpoint terms and an absolutely
convergent second-order remainder. -/
theorem tsum_eulerMaclaurin_halfLine_two {f f' f'' : ℝ→ℂ}
    (hf : ∀ t,0≤t → HasDerivAt f (f' t) t) (hf' : ∀ t,0≤t → HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Ici 0)) (hs : Summable (fun n : ℕ => f n))
    (hd : Tendsto (fun n : ℕ => f' n) atTop (𝓝 0)) (hi : IntegrableOn f (Ioi 0))
    (hr : IntegrableOn (fun t => (bernoulliKernel 2 t:ℂ)*f'' t) (Ioi 0)) :
    (∑' n : ℕ,f n)=(∫ t in Ioi (0:ℝ),f t)+f 0/2-(bernoulliKernel 2 0:ℂ)*f' 0-
      ∫ t in Ioi (0:ℝ),(bernoulliKernel 2 t:ℂ)*f'' t := by
  have h₁ := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop
  have h₂ := intervalIntegral_tendsto_integral_Ioi 0 hr tendsto_natCast_atTop_atTop
  have H := ((h₁.add ((hs.tendsto_atTop_zero.add_const (f 0)).div_const 2)).add
    ((hd.sub_const (f' 0)).const_mul (bernoulliKernel 2 0:ℂ))).sub h₂
  simp only [zero_add,zero_sub,mul_neg,←sub_eq_add_neg] at H
  apply tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  apply H.congr
  intro N
  exact (sum_range_eulerMaclaurin_two N (fun t ht => hf t ht.1) (fun t ht => hf' t ht.1)
    (hc.mono Set.Icc_subset_Ici_self)).symm

end AnalyticNumberTheory.AnalyticTools.Summation
