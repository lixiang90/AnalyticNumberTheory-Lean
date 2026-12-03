import AnalyticNumberTheory.AnalyticTools.HankelMellin
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleResidues

/-! # Deforming a Hankel contour across finitely many simple poles -/

noncomputable section
open Complex Real Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.AnalyticTools

/-- The four edges in logarithmic coordinates give the outer arc minus the inner arc
and the Mellin jump across their common ray. -/
theorem hankelLogKernel_rectangle {K : ℂ→ℂ} {s : ℂ} {x X : ℝ} (hx : x≤X)
    (hK : ContinuousOn (fun t : ℝ => K t) (Icc (Real.exp x) (Real.exp X))) :
    rectangleBoundary (hankelLogKernel K s) ⟨x,0⟩ ⟨X,2*π⟩ =
      hankelMellinArc K s X-hankelMellinArc K s x -
      (Complex.exp (s*(2*π*I))-1)*(∫ t : ℝ in Real.exp x..Real.exp X,K t*(t:ℂ)^(s-1)) := by
  rw [←hankelLogKernel_substitute hx hK]
  simp only [rectangleBoundary,Complex.ofReal_zero,zero_mul,add_zero,hankelLogKernel_upper,
    intervalIntegral.integral_const_mul]
  change _-Complex.exp (s*(2*π*I))*(∫ t : ℝ in x..X,hankelLogKernel K s t)+
    hankelMellinArc K s X-hankelMellinArc K s x=_
  ring

/-- Moving the full Hankel contour outwards adds 2πi times the residues
of the lifted kernel in the intervening log rectangle. -/
theorem hankelMellin_deform_simplePoles {K : ℂ→ℂ} {s : ℂ} {x X : ℝ} (hx : x<X)
    (hK : ContinuousOn (fun t : ℝ => K t) (Icc (Real.exp x) (Real.exp X)))
    (hi : IntegrableOn (fun t : ℝ => K t*(t:ℂ)^(s-1)) (Ioi (Real.exp x)))
    (Z : Finset ℂ) (r : ℂ→ℂ)
    (hZ : ∀ p ∈ Z, p.re∈Ioo x X ∧ p.im∈Ioo 0 (2*π))
    (hreg : ∀ w ∈ Icc x X ×ℂ Icc 0 (2*π), w∉Z → DifferentiableAt ℂ (hankelLogKernel K s) w)
    (hp : ∀ p ∈ Z, HasSimplePrincipalPartAt (hankelLogKernel K s) p (r p)) :
    (hankelMellinArc K s X+(Complex.exp (s*(2*π*I))-1)*
      ∫ t : ℝ in Ioi (Real.exp X),K t*(t:ℂ)^(s-1)) -
    (hankelMellinArc K s x+(Complex.exp (s*(2*π*I))-1)*
      ∫ t : ℝ in Ioi (Real.exp x),K t*(t:ℂ)^(s-1)) = 2*π*I*∑ p ∈ Z, r p := by
  have H := rectangleBoundary_eq_sum_simpleResidues hx (by positivity) Z r hZ hreg hp
  rw [hankelLogKernel_rectangle hx.le hK] at H
  have hi' := hi.mono_set (Ioi_subset_Ioi (Real.exp_le_exp.mpr hx.le))
  rw [←intervalIntegral.integral_interval_add_Ioi hi hi']
  linear_combination H

end AnalyticNumberTheory.AnalyticTools
