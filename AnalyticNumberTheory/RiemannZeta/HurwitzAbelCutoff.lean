import AnalyticNumberTheory.RiemannZeta.DampedHurwitzSummation
import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurin

/-! # The finite part of an exponentially damped Hurwitz sum -/

noncomputable section
open Complex Real Set Finset Filter HurwitzZeta MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- At zero damping the endpoint terms and the absolutely integrable remainder
give the continued Hurwitz zeta value throughout the strip 0 < Re s < 2. -/
theorem hurwitzAbelCorrection_zero {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hl : 0<s.re) (hr : s.re<2) :
    hurwitzAbelCorrection a s 0=hurwitzZeta a (1-s) := by
  have hs : s≠0 := by intro e;subst s;norm_num at hl
  have hp : 0<0+a := by simpa using ha.1
  have h₁ : 1-s≠1 := by intro e;apply hs;linear_combination -e
  have H := hurwitzZeta_eulerMaclaurin_all_orders ha (x:=0) le_rfl (k:=2) (by decide)
    (s:=1-s) (by simp;linarith) h₁
  have htail := hurwitzBernoulliRemainder_eq_integral (k:=2) (by decide) hp
    (s:=1-s) (by simp;linarith)
  have hh : (∫ t in Ioc 0 a,gammaLaplaceKernel s (0:ℝ) t)=(a:ℂ)^s/s := by
    simp only [Complex.ofReal_zero,gammaLaplaceKernel,neg_zero,zero_mul,Complex.exp_zero,one_mul]
    rw [←intervalIntegral.integral_of_le ha.1.le,integral_cpow (Or.inl (by simp;linarith : -1<(s-1).re))]
    simp [Complex.zero_cpow hs]
  have hR : (∫ t in Ioi (0:ℝ),(bernoulliKernel 2 t:ℂ)*gammaLaplaceSecondDerivative s (0:ℝ) (t+a))=
      ((s-1)*(s-2))*(∫ t in Ioi (0:ℝ),hurwitzBernoulliIntegrand 2 a (1-s) t) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold gammaLaplaceSecondDerivative gammaLaplaceKernel hurwitzBernoulliIntegrand
    simp only [Complex.ofReal_zero,neg_zero,zero_mul,mul_zero,Complex.exp_zero,one_mul,sub_zero,
      zero_pow (by decide : 2≠0),add_zero,Nat.cast_ofNat]
    rw [show s-2-1= -(1-s+2) by ring];ring
  rw [hurwitzAbelCorrection,hh,hR,H,hurwitzEulerMaclaurinExpansion,htail]
  simp only [Nat.floor_zero,Finset.Icc_self,Finset.sum_singleton,Nat.cast_zero,zero_add,
    sum_range_succ,sum_range_zero,hurwitzEulerMaclaurinTerm,ascPochhammer_succ_eval,
    ascPochhammer_zero,Polynomial.eval_one,Nat.cast_one,add_zero,one_mul,
    gammaLaplaceDerivative,gammaLaplaceKernel,Complex.ofReal_zero,neg_zero,zero_mul,
    Complex.exp_zero,sub_zero,bernoulliKernel_one,sawtooth,Int.fract_zero]
  norm_num only [Finset.sum_singleton,one_add_one_eq_two,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_ofNat]
  rw [show 1-(1-s)=s by ring,show 1-s-1= -s by ring,show -(1-s)=s-1 by ring,
    show -(1-s+1)=s-2 by ring,show s-1-1=s-2 by ring]
  push_cast
  ring

/-- As the positive damping tends to zero, subtraction of its gamma integral
leaves the Hurwitz value. The ordinary shifted sum is absolutely convergent for
each positive damping parameter. -/
theorem tendsto_dampedHurwitz_sub_gamma {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ}
    (hl : 0<s.re) (hr : s.re<2) :
    Tendsto (fun ε : ℝ => (∑' n : ℕ,((n:ℂ)+(a:ℂ))^(s-1)*
      Complex.exp (-(ε:ℂ)*((n:ℂ)+(a:ℂ))))-(ε:ℂ)^(-s)*Complex.Gamma s)
      (𝓝[>] 0) (𝓝 (hurwitzZeta a (1-s))) := by
  rw [←hurwitzAbelCorrection_zero ha hl hr]
  apply (tendsto_hurwitzAbelCorrection ha.1 hl hr).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0<ε)
  simpa only [gammaLaplaceKernel,Complex.ofReal_add,Complex.ofReal_natCast,mul_comm] using
    (dampedHurwitz_sub_gamma ha.1 hε hl hr).symm

end AnalyticNumberTheory.RiemannZeta
