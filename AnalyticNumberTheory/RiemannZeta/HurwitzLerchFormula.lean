import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurin
import AnalyticNumberTheory.AnalyticTools.Gamma.Stirling

/-! # Lerch's formula for the derivative of Hurwitz zeta at zero -/

noncomputable section
open Set Complex Real Filter HurwitzZeta MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.RiemannZeta

/-- At the zero endpoint and zero weight the continued first Bernoulli tail
is exactly the negative of the Stirling remainder for log gamma. -/
theorem hurwitzBernoulliRemainder_zero_eq_neg_stirling {a : ℝ} (ha : 0<a) :
    hurwitzBernoulliRemainder 1 a 0 0= -(stirlingRemainderReal a:ℂ) := by
  rw [←stirlingRemainder_ofReal ha,hurwitzBernoulliRemainder,stirlingRemainder]
  have hb : bernoulliKernel 2 (0:ℝ)=1/12 := by simpa using bernoulliKernel_two_natCast 0
  have hi (u : ℝ) : hurwitzBernoulliIntegrand 2 a 0 u=(bernoulliKernel 2 u:ℂ)/((u:ℂ)+a)^2 := by
    simp only [hurwitzBernoulliIntegrand,zero_add,Nat.cast_ofNat,Complex.cpow_neg,Complex.cpow_two,
      Complex.ofReal_add,div_eq_mul_inv]
  simp only [Nat.cast_one,zero_add,Nat.reduceAdd,hb,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.cpow_neg,Complex.cpow_one,one_mul,hi]
  ring

/-- Lerch's formula at every positive shift up to and including one. The
derivative is taken in the complex weight variable. -/
theorem hasDerivAt_hurwitzZeta_zero_lerch {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) :
    HasDerivAt (hurwitzZeta (a:UnitAddCircle)) ((Real.log (Real.Gamma a)-Real.log (2*π)/2:ℝ):ℂ) 0 := by
  let R := hurwitzBernoulliRemainder 1 a 0
  have h₁ : bernoulliKernel 1 (0:ℝ)= -1/2 := by rw [bernoulliKernel_one]; simpa using sawtooth_natCast 0
  have he : hurwitzZeta (a:UnitAddCircle) =ᶠ[𝓝 (0:ℂ)] fun s : ℂ =>
      (1/2:ℂ)*(a:ℂ)^(-s)+(a:ℂ)^(1-s)/(s-1)-s*R s := by
    filter_upwards [(isOpen_lt (continuous_const (y:=(-1:ℝ))) Complex.continuous_re).mem_nhds
      (show -1<(0:ℂ).re by norm_num),compl_singleton_mem_nhds (zero_ne_one : (0:ℂ)≠1)] with s hs hn
    rw [hurwitzZeta_eulerMaclaurin_all_orders ha (x:=0) le_rfl (k:=1) le_rfl (by simpa using hs) hn]
    simp only [hurwitzEulerMaclaurinExpansion,hurwitzEulerMaclaurinTerm,Nat.floor_zero,Finset.Icc_self,
      Finset.sum_singleton,Nat.cast_zero,zero_add,Finset.sum_range_one,ascPochhammer_zero,Polynomial.eval_one,
      add_zero,ascPochhammer_succ_eval,one_mul,h₁,Complex.ofReal_div,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat,R]
    ring
  have hbase := Complex.ofReal_ne_zero.mpr ha.1.ne'
  have hP := (hasDerivAt_id (0:ℂ)).neg.const_cpow (Or.inl hbase)
  have hQ := ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id _)).const_cpow (Or.inl hbase)
  have hR := (differentiableAt_hurwitzBernoulliRemainder (k:=1) (a:=a) (x:=0) (s:=0)
    (by simpa using ha.1) (by norm_num)).hasDerivAt
  have h := (((hP.const_mul (1/2:ℂ)).add (hQ.div ((hasDerivAt_id (0:ℂ)).sub_const 1)
    (by norm_num))).sub ((hasDerivAt_id (0:ℂ)).mul hR)).congr_of_eventuallyEq he
  convert h using 1
  simp only [Pi.neg_apply,Pi.sub_apply,id_eq,neg_zero,Complex.cpow_zero,one_mul,sub_zero,Complex.cpow_one,zero_sub,
    zero_mul,add_zero,sub_neg_eq_add,hurwitzBernoulliRemainder_zero_eq_neg_stirling ha.1,
    ←Complex.ofReal_log ha.1.le]
  rw [real_log_gamma_eq_stirling ha.1]
  push_cast
  ring

/-- The derivative of the Riemann zeta function at zero, obtained by putting
a=1 in Lerch's formula. -/
theorem deriv_riemannZeta_zero_of_lerch :
    deriv riemannZeta 0= -(Real.log (2*π):ℂ)/2 := by
  have h := (hasDerivAt_hurwitzZeta_zero_lerch (a:=1) ⟨zero_lt_one,le_rfl⟩).deriv
  rw [AddCircle.coe_period,hurwitzZeta_zero] at h
  simpa [neg_div] using h

end AnalyticNumberTheory.RiemannZeta
