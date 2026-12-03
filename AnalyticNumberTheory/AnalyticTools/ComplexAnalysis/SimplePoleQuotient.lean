import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleResidues

/-! # Residue of an analytic quotient at a simple denominator zero -/

open Complex Set Filter
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- At a simple denominator zero p, the quotient of analytic functions
has principal part (f(p)/g'(p))/(z-p). The numerator may vanish at p. -/
theorem hasSimplePrincipalPartAt_quotient {f g : ℂ → ℂ} {p d : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (hp : g p=0)
    (hd : HasDerivAt g d p) (hd₀ : d≠0) :
    HasSimplePrincipalPartAt (fun z => f z/g z) p (f p/d) := by
  let u := dslope g p
  have hu : AnalyticAt ℂ u p := hg.dslope p
  have huv : u p=d := by change dslope g p p=d;rw [dslope_same,hd.deriv]
  have h := hasSimplePrincipalPartAt_div_sub (hf.div hu (huv ▸ hd₀))
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,?_⟩
  filter_upwards [he] with z hz
  have hgz : (z-p)*u z = g z := by simpa [u,smul_eq_mul,hp] using sub_smul_dslope g p z
  change (f z/u z)/(z-p)=(f p/u p)/(z-p)+v z at hz
  rw [huv,div_div,mul_comm (u z),hgz] at hz
  exact hz

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
