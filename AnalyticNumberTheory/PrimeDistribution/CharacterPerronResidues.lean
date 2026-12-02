import AnalyticNumberTheory.PrimeDistribution.TwistedMidpointPerron
import AnalyticNumberTheory.DirichletLFunctions.LogDerivativeAtOrigin
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogDerivativeResidues
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HigherCauchy

/-! # Residues of the sharp character Perron integral, including the double pole at zero -/

noncomputable section

open Complex Filter Finset
open scoped Topology
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem analyticAt_weight {x : ℝ} (hx : 0 < x) (p : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (x : ℂ)^s) p :=
  (show Differentiable ℂ (fun s : ℂ => (x : ℂ)^s) from fun _ =>
    differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt p

/-- Removing the order-two term of the character Perron integrand leaves only simple poles. -/
def regularizedCharacterPerron (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  characterPerronIntegrand χ x s + (1-(parityExp χ : ℂ))/s^2

omit [NeZero q] in
/-- The removed order-two term integrates to zero around any rectangle containing the origin. -/
theorem rectangleBoundary_characterPerron_doublePole (χ : DirichletCharacter ℂ q) {z w : ℂ}
    (hl : z.re < 0) (hr : 0 < w.re) (hb : z.im < 0) (ht : 0 < w.im) :
    rectangleBoundary (fun s : ℂ => (1-(parityExp χ : ℂ))/s^2) z w = 0 := by
  simpa using rectangleBoundary_cauchy_pow (p:=0) (z:=z) (w:=w) (f:=fun _ => 1-(parityExp χ : ℂ)) 1
    (fun _ _ => analyticAt_const) hl hr hb ht

/-- The simple residue at zero equals −bχ for odd characters and −bχ−log x for even ones. -/
theorem characterPerron_principalPart_origin (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    HasSimplePrincipalPartAt (regularizedCharacterPerron χ x) 0
      (-characterOriginConstant χ - (1-(parityExp χ : ℂ))*(Real.log x : ℂ)) := by
  obtain ⟨g,hg,hg₀,hL⟩ := exists_analytic_logDeriv_LFunction_origin hp hq
  let W (z : ℂ) := (x : ℂ)^z
  let e : ℂ := 1-(parityExp χ : ℂ)
  let v (z : ℂ) := -(g z*W z) - e*dslope W 0 z
  have hw : AnalyticAt ℂ W 0 := analyticAt_weight hx 0
  have hv : AnalyticAt ℂ v 0 := (hg.mul hw).neg.sub (analyticAt_const.mul (hw.dslope 0))
  have hd : deriv W 0 = (Real.log x : ℂ) := by
    have H := ((hasDerivAt_id (0:ℂ)).const_cpow (c := (x : ℂ)) (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).deriv
    simpa only [W,id_eq,Complex.cpow_zero,one_mul,mul_one,Complex.ofReal_log hx.le] using H
  have hv₀ : v 0 = -characterOriginConstant χ - e*(Real.log x : ℂ) := by
    change -(g 0*W 0)-e*dslope W 0 0 = _
    rw [dslope_same, hd, hg₀, show W 0 = 1 from Complex.cpow_zero _, mul_one]
  obtain ⟨u,hu,hv'⟩ := hasSimplePrincipalPartAt_div_sub hv
  refine ⟨u,hu,?_⟩
  filter_upwards [hL,hv',self_mem_nhdsWithin] with z hLz hz hz₀
  change z ≠ 0 at hz₀
  change v z/(z-0) = v 0/(z-0)+u z at hz
  rw [hv₀] at hz
  change characterPerronIntegrand χ x z + e/z^2 = (-characterOriginConstant χ - e*(Real.log x : ℂ))/(z-0)+u z
  rw [← hz, characterPerronIntegrand,hLz]
  simp only [v,W,dslope_of_ne _ hz₀,slope_def_field,sub_zero,Complex.cpow_zero]
  change -(e/z+g z)*(x : ℂ)^z/z+e/z^2 = (-(g z*(x : ℂ)^z)-e*(((x : ℂ)^z-1)/z))/z
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- At a nonzero zero the residue is minus its multiplicity times x^ρ/ρ.
The statement includes regular nonzero points as the case of multiplicity zero. -/
theorem characterPerron_principalPart_nonzero (hn : χ ≠ 1) {x : ℝ} (hx : 0 < x)
    {p : ℂ} (hp : p ≠ 0) :
    HasSimplePrincipalPartAt (regularizedCharacterPerron χ x) p
      (-((analyticOrderNatAt χ.LFunction p : ℂ)*((x : ℂ)^p/p))) := by
  have ha := (differentiable_LFunction_of_ne_one hn).analyticAt p
  have hfin : analyticOrderAt χ.LFunction p ≠ ⊤ := by
    apply (differentiable_LFunction_of_ne_one hn).differentiableOn.analyticOnNhd isOpen_univ
      |>.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ (1:ℂ)) (Set.mem_univ p)
    rw [analyticOrderAt_eq_zero.mpr (.inr (χ.LFunction_ne_zero_of_one_le_re (.inl hn) (by simp)))]
    simp
  have hw : AnalyticAt ℂ (fun z => -((x : ℂ)^z/z)) p := ((analyticAt_weight hx p).div analyticAt_id hp).neg
  obtain ⟨g,hg,hp'⟩ := (hasSimplePrincipalPartAt_logDeriv ha hfin).mul_analytic hw
  let K (z : ℂ) := (1-(parityExp χ : ℂ))/z^2
  have hK : AnalyticAt ℂ K p := analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero 2 hp)
  refine ⟨fun z => g z+K z,hg.add hK,?_⟩
  filter_upwards [hp'] with z hz
  change logDeriv χ.LFunction z * -((x : ℂ)^z/z) =
    (analyticOrderNatAt χ.LFunction p : ℂ) * -((x : ℂ)^p/p)/(z-p)+g z at hz
  change -logDeriv χ.LFunction z*(x : ℂ)^z/z + K z =
    (-((analyticOrderNatAt χ.LFunction p : ℂ)*((x : ℂ)^p/p)))/(z-p)+(g z+K z)
  linear_combination hz

end AnalyticNumberTheory.PrimeDistribution
