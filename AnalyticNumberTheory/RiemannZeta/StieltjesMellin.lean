import AnalyticNumberTheory.RiemannZeta.HurwitzExponentialMellin
import AnalyticNumberTheory.RiemannZeta.StieltjesSpecialValues

/-! # Real integral formulas for the first Laurent coefficient and digamma -/

noncomputable section
open Complex Real Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.RiemannZeta

/-- Absolutely convergent real integral for the constant term at the Hurwitz pole. -/
theorem generalizedStieltjesConstant_zero_integral {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) :
    let f := fun t : ℝ => Real.exp (-a*t)/(1-Real.exp (-t))-Real.exp (-t)/t
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)=generalizedStieltjesConstant a 0 := by
  let f := fun t : ℝ => Real.exp (-a*t)/(1-Real.exp (-t))-Real.exp (-t)/t
  change IntegrableOn f _ ∧ (∫ t in Ioi (0:ℝ),f t)=_
  have hK : hurwitzExponentialMellinKernel a = fun t : ℝ => (f t:ℂ) := by
    ext t
    simp only [f,hurwitzExponentialMellinKernel,hurwitzMellinKernel,Complex.ofReal_sub,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  obtain ⟨hi,he⟩ := hurwitzZetaRegularPart_exponential_mellin ha (s:=1) (by norm_num)
  simp only [MellinConvergent,mellin,sub_self,Complex.cpow_zero,one_smul,hK,
    Complex.Gamma_one,one_mul,integral_complex_ofReal] at hi he
  have hc := ofReal_generalizedStieltjesConstant (a:UnitAddCircle) 0
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at hc
  exact ⟨IntegrableOn.iff_ofReal.mpr hi,Complex.ofReal_injective (he.trans hc.symm)⟩

/-- The real digamma function is the integral of exp(-t)/t minus the geometric
Hurwitz kernel over the positive ray. -/
theorem realDigamma_eq_exponential_integral {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) :
    realDigamma a=∫ t in Ioi (0:ℝ), Real.exp (-t)/t-Real.exp (-a*t)/(1-Real.exp (-t)) := by
  have h := (generalizedStieltjesConstant_zero_integral ha).2
  rw [generalizedStieltjesConstant_zero_eq_neg_digamma ha] at h
  rw [show (fun t : ℝ => Real.exp (-t)/t-Real.exp (-a*t)/(1-Real.exp (-t)))=
      fun t : ℝ => -(Real.exp (-a*t)/(1-Real.exp (-t))-Real.exp (-t)/t) by ext;ring,integral_neg]
  exact (neg_eq_iff_eq_neg.mpr h).symm

end AnalyticNumberTheory.RiemannZeta
