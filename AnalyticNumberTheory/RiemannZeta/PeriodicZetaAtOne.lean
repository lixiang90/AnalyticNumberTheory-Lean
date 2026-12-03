import AnalyticNumberTheory.RiemannZeta.PeriodicZetaContinuation
import AnalyticNumberTheory.RiemannZeta.HurwitzLerchFormula
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalSpecialDerivatives

/-! # Periodic zeta at one from the differentiated reflection equation -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.RiemannZeta

/-- At a nontrivial shift, differentiating the inverse functional equation at
zero expresses the value at one in terms of two Hurwitz derivatives and values. -/
theorem expZeta_one_of_hurwitz_derivatives (a : UnitAddCircle) (ha : a≠0) :
    expZeta a 1=deriv (hurwitzZeta a) 0+deriv (hurwitzZeta (-a)) 0+
      (π:ℂ)*I/2*(hurwitzZeta a 0-hurwitzZeta (-a) 0) := by
  have hz : hurwitzZeta a 0+hurwitzZeta (-a) 0=0 := by
    have h := hurwitzZetaEven_eq a 0
    rw [hurwitzZetaEven_apply_zero,ite_eq_right ha] at h
    linear_combination -2*h
  let q : ℂ := π*I/2
  have hG : HasDerivAt (fun s : ℂ => (Complex.Gamma s)⁻¹) 1 0 := by
    simpa using hasDerivAt_invGamma_neg_nat 0
  have hF : DifferentiableAt ℂ (fun s : ℂ => expZeta a (1-s)) 0 :=
    (differentiableAt_expZeta a _ (Or.inr ha)).comp 0 ((differentiableAt_const 1).sub differentiableAt_id)
  have hL : HasDerivAt (fun s : ℂ => expZeta a (1-s)/Complex.Gamma s) (expZeta a 1) 0 := by
    simpa [div_eq_mul_inv] using hF.hasDerivAt.fun_mul hG
  have hP (c : ℂ) : HasDerivAt (fun s : ℂ => Complex.exp (c*s)) c 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul c).cexp
  have hZ (b : UnitAddCircle) := (differentiableAt_hurwitzZeta b (zero_ne_one : (0:ℂ)≠1)).hasDerivAt
  have hpow : DifferentiableAt ℂ (fun s : ℂ => (2*(π:ℂ))^(-s)) 0 :=
    differentiableAt_id.neg.const_cpow (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hR := hpow.hasDerivAt.fun_mul (((hP q).fun_mul (hZ a)).add ((hP (-q)).fun_mul (hZ (-a))))
  have he : (fun s : ℂ => expZeta a (1-s)/Complex.Gamma s) =ᶠ[𝓝 (0:ℂ)]
      fun s => (2*(π:ℂ))^(-s)*(Complex.exp (q*s)*hurwitzZeta a s+Complex.exp (-q*s)*hurwitzZeta (-a) s) := by
    filter_upwards [compl_singleton_mem_nhds (zero_ne_one : (0:ℂ)≠1)] with s hs
    rw [expZeta_div_gamma_of_hurwitz a hs (Or.inr ha),periodicZetaReflectionFactor]
    rw [show (π:ℂ)*I*s/2=q*s by dsimp [q];ring,show -(π:ℂ)*I*s/2= -q*s by dsimp [q];ring]
  have hv := hL.unique (hR.congr_of_eventuallyEq he)
  simp only [Pi.add_apply,neg_zero,Complex.cpow_zero,mul_zero,Complex.exp_zero,one_mul,hz,zero_add] at hv
  rw [hv];dsimp [q];ring

/-- For 0 < a < 1 the real part of periodic zeta at one is
-log 2 - log(sin(πa)) and its imaginary part is π(1/2-a). -/
theorem expZeta_at_one_log_sine {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) :
    expZeta a 1=(1/2-(a:ℂ))*π*I-(Real.log 2:ℂ)-Real.log (Real.sin (π*a)) := by
  have hb : 1-a∈Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,by linarith [ha.1]⟩
  have hcircle : ((1-a:ℝ):UnitAddCircle)= -(a:UnitAddCircle) := by rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
  have hne : (a:UnitAddCircle)≠0 := fun h => ha.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ha.1.le,ha.2⟩).mp h)
  have hA := hurwitzZeta_at_zero (a:=a) ⟨ha.1,ha.2.le⟩
  have hB := hurwitzZeta_at_zero hb
  have hD := (hasDerivAt_hurwitzZeta_zero_lerch hb).deriv
  rw [hcircle] at hB hD
  have hsin : 0<Real.sin (π*a) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
    (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr ha.2)])
  have hg := congrArg Real.log (Real.Gamma_mul_Gamma_one_sub a)
  rw [Real.log_mul (Real.Gamma_pos_of_pos ha.1).ne' (Real.Gamma_pos_of_pos hb.1).ne',
    Real.log_div Real.pi_ne_zero hsin.ne'] at hg
  have hc := congrArg (fun x : ℝ => (x:ℂ)) hg
  rw [Complex.ofReal_add,Complex.ofReal_sub] at hc
  rw [expZeta_one_of_hurwitz_derivatives _ hne,hA,hB,
    (hasDerivAt_hurwitzZeta_zero_lerch (a:=a) ⟨ha.1,ha.2.le⟩).deriv,hD,Real.log_mul (by norm_num) Real.pi_ne_zero]
  push_cast
  linear_combination hc

end AnalyticNumberTheory.RiemannZeta
