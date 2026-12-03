import AnalyticNumberTheory.RiemannZeta.PeriodicZetaContinuation
import AnalyticNumberTheory.RiemannZeta.StieltjesSpecialValues
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Periodic zeta at weight zero from cancellation of the Hurwitz poles -/

noncomputable section
open Set Complex Real Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The value at weight zero expressed through the finite parts at opposite
shifts. The formula includes the trivial shift on the circle. -/
theorem expZeta_zero_of_stieltjes (a : UnitAddCircle) :
    expZeta a 0= (-(π:ℂ)+I*((generalizedStieltjesConstant a 0:ℂ)-generalizedStieltjesConstant (-a) 0))/(2*π) := by
  let q : ℂ := π*I/2
  let P (s : ℂ) := Complex.exp (q*s)
  let M (s : ℂ) := Complex.exp (-q*s)
  have hP : P 1=I := by
    dsimp [P,q];rw [mul_one,show (π:ℂ)*I/2=(π:ℂ)/2*I by ring,Complex.exp_pi_div_two_mul_I]
  have hM : M 1= -I := by
    dsimp [M,q];rw [mul_one,show -((π:ℂ)*I/2)= -(π:ℂ)/2*I by ring,Complex.exp_neg_pi_div_two_mul_I]
  have dP : HasDerivAt P (P 1*q) 1 := by
    simpa [P,mul_comm] using ((hasDerivAt_id (1:ℂ)).const_mul q).cexp
  have dM : HasDerivAt M (M 1*(-q)) 1 := by
    simpa [M,mul_comm] using ((hasDerivAt_id (1:ℂ)).const_mul (-q)).cexp
  have hsum : HasDerivAt (fun s => P s+M s) (-(π:ℂ)) 1 := by
    apply (dP.add dM).congr_deriv
    rw [hP,hM];dsimp [q];linear_combination (π:ℂ)*Complex.I_mul_I
  have hsl := hsum.tendsto_slope
  have hreg (b : UnitAddCircle) : Tendsto (hurwitzZetaRegularPart b) (𝓝[≠] (1:ℂ))
      (𝓝 (generalizedStieltjesConstant b 0:ℂ)) := by
    have hc := ofReal_generalizedStieltjesConstant b 0
    simp only [pow_zero,one_mul,iteratedDeriv_zero] at hc
    rw [hc];exact (differentiable_hurwitzZetaRegularPart b 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpow : ContinuousAt (fun s : ℂ => (2*(π:ℂ))^(-s)) 1 :=
    (differentiableAt_id.neg.const_cpow (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))).continuousAt
  have H := (hpow.tendsto.mono_left nhdsWithin_le_nhds).mul
    ((hsl.add ((dP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hreg a))).add
      ((dM.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hreg (-a))))
  have hlim := H.congr' (f₂:=periodicZetaReflectionFactor a) (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s≠1)
    simp only [slope_def_field,hP,hM,add_neg_cancel,sub_zero,periodicZetaReflectionFactor,
      hurwitzZeta_eq_pole_add_regularPart _ hs]
    dsimp [P,M,q]
    rw [show (π:ℂ)*I*s/2=(π*I/2)*s by ring,show -(π:ℂ)*I*s/2= -(π*I/2)*s by ring]
    ring)
  have hv := tendsto_nhds_unique (tendsto_periodicZetaReflectionFactor_one a) hlim
  rw [hv,hP,hM,Complex.cpow_neg_one];ring

/-- At a nonintegral shift the value of periodic zeta at zero is
(-1 + i cot(πa))/2. -/
theorem expZeta_at_zero_cotangent {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) :
    expZeta a 0=(-1+I*(Real.cot (π*a):ℂ))/2 := by
  have hr := congrArg (fun x : ℝ => (x:ℂ)) (generalizedStieltjesConstant_zero_reflection ha)
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,AddCircle.coe_sub,AddCircle.coe_period,zero_sub] at hr
  rw [expZeta_zero_of_stieltjes,hr]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end AnalyticNumberTheory.RiemannZeta
