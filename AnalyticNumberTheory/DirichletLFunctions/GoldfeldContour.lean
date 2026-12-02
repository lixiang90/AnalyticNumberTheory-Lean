import AnalyticNumberTheory.DirichletLFunctions.FourCharacterRiesz
import AnalyticNumberTheory.DirichletSeries.QuarticRieszKernel
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.TwoRealPoles

/-! # The two residues in Goldfeld's quartic contour shift -/

noncomputable section

open Complex Real MeasureTheory Set
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.DirichletLFunctions

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The residue at one of the product of zeta with the three nonprincipal L-functions. -/
def fourCharacterResidue (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n) : ℂ :=
  χ.LFunction 1*ψ.LFunction 1*(characterProduct ℂ m n (χ,ψ)).LFunction 1

/-- The integrand in the fourth Riesz mean of the four-character product translated by β. -/
def goldfeldQuarticIntegrand (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (β x : ℝ) (w : ℂ) : ℂ :=
  fourCharacterLProduct χ ψ ((β:ℂ)+w)*(x:ℂ)^w/rieszDenom 4 w

/-- The two residues give F(β)/24 and λ x^(1−β) divided by the five Riesz factors at 1−β.
The endpoint integrals use real height as their variable. -/
theorem goldfeld_quartic_contour_identity
    {χ : DirichletCharacter ℂ m} {ψ : DirichletCharacter ℂ n} (hχ : χ≠1) (hψ : ψ≠1)
    (hη : characterProduct ℂ m n (χ,ψ)≠1) {β x D T : ℝ} (hβ : 0<β) (hβ' : β<1) (hx : 0<x)
    (hleft : Integrable (fun t : ℝ => goldfeldQuarticIntegrand χ ψ β x ((-β:ℝ)+t*I)))
    (hright : Integrable (fun t : ℝ => goldfeldQuarticIntegrand χ ψ β x ((2:ℂ)+t*I)))
    (hd : ∀ u∈Icc (-β) 2, ∀ t : ℝ, T≤|t| →
      ‖goldfeldQuarticIntegrand χ ψ β x ((u:ℂ)+t*I)‖≤D/(1+t^2)) :
    let p := 1-β
    ((∫ t : ℝ, goldfeldQuarticIntegrand χ ψ β x ((2:ℂ)+t*I))-
      (∫ t : ℝ, goldfeldQuarticIntegrand χ ψ β x ((-β:ℝ)+t*I)))/(2*(π:ℂ)) =
      fourCharacterLProduct χ ψ (β:ℂ)/24+
        fourCharacterResidue χ ψ*(x:ℂ)^(p:ℂ)/((p:ℂ)*quarticRieszTail (p:ℂ)) := by
  intro p
  let η := characterProduct ℂ m n (χ,ψ)
  let A (z : ℂ) := χ.LFunction z*ψ.LFunction z*η.LFunction z
  let g (w : ℂ) := riemannZeta₁ ((β:ℂ)+w)*A ((β:ℂ)+w)*(x:ℂ)^w/quarticRieszTail w
  have hp : 0<p := by dsimp [p]; linarith
  have hpc : (p:ℂ)≠0 := ofReal_ne_zero.mpr hp.ne'
  have hx' : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.ne'
  have hcast : (p:ℂ)=1-(β:ℂ) := by dsimp [p]; push_cast; rfl
  have hA : Differentiable ℂ A := ((DirichletCharacter.differentiable_LFunction hχ).mul
    (DirichletCharacter.differentiable_LFunction hψ)).mul (DirichletCharacter.differentiable_LFunction hη)
  have hg (w : ℂ) (hw : w.re∈Icc (-β) 2) : AnalyticAt ℂ g w := by
    have hs : AnalyticAt ℂ (fun z : ℂ => (β:ℂ)+z) w := analyticAt_const.add analyticAt_id
    have hpow : AnalyticAt ℂ (fun z : ℂ => (x:ℂ)^z) w :=
      (differentiable_id.const_cpow (Or.inl hx')).analyticAt w
    have htail : AnalyticAt ℂ (fun z : ℂ => quarticRieszTail z) w := by unfold quarticRieszTail; fun_prop
    exact ((((differentiable_riemannZeta₁.analyticAt _).comp hs).mul ((hA.analyticAt _).comp hs)).mul hpow).div
      htail (quarticRieszTail_ne_zero (by linarith [hw.1]))
  have he (w : ℂ) (_ : w≠0) (hw : w≠(p:ℂ)) :
      goldfeldQuarticIntegrand χ ψ β x w=g w/(w*(w-p)) := by
    have hs : (β:ℂ)+w≠1 := by intro H; apply hw; rw [hcast]; linear_combination H
    have hr : (β:ℂ)+w-1=w-(p:ℂ) := by rw [hcast]; ring
    simp only [goldfeldQuarticIntegrand,fourCharacterLProduct,rieszDenom_four_eq,g,A,η,
      riemannZeta_eq_inv_sub_mul hs,hr,div_eq_mul_inv,mul_inv_rev]
    ring
  have H := integral_verticalLines_two_real_poles (neg_lt_zero.mpr hβ) hp
    (show p<2 by dsimp [p]; linarith) hg _ he hleft hright hd
  have hp1 : (β:ℂ)+(p:ℂ)=1 := by rw [hcast]; ring
  have hb1 : (β:ℂ)≠1 := by exact_mod_cast hβ'.ne
  have hζ : riemannZeta₁ (β:ℂ) = -(p:ℂ)*riemannZeta (β:ℂ) := by
    rw [riemannZeta_eq_inv_sub_mul hb1,show -(p:ℂ)=(β:ℂ)-1 by rw [hcast];ring,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hb1)]
  have hg₀ : g 0 = -(p:ℂ)*fourCharacterLProduct χ ψ (β:ℂ)/24 := by
    simp [g,quarticRieszTail,hζ,fourCharacterLProduct,A,η]; ring
  have hgp : g (p:ℂ) = fourCharacterResidue χ ψ*(x:ℂ)^(p:ℂ)/quarticRieszTail (p:ℂ) := by
    simp [g,hp1,riemannZeta₁,A,η,fourCharacterResidue]
  have hπ : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht := quarticRieszTail_ne_zero (z:=(p:ℂ)) (by simp; linarith)
  norm_num only [Complex.ofReal_ofNat] at H
  rw [H,hg₀,hgp]
  field_simp [hpc,hπ,ht] <;> ring

end AnalyticNumberTheory.DirichletLFunctions
