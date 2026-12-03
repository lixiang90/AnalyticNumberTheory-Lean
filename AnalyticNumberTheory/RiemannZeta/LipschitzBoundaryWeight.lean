import AnalyticNumberTheory.RiemannZeta.HurwitzRegularPart
import AnalyticNumberTheory.RiemannZeta.HurwitzLipschitzFunctionalEquation
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues

/-! # Entire interpolation of the boundary values of the regular Lipschitz sum -/

noncomputable section
open Complex Real Filter Set HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- The entire interpolation of the zero-coordinate boundary value of the
Lipschitz sum. The displaced reciprocal gamma regularizes the weight s=0. -/
def lipschitzBoundaryWeight (a : UnitAddCircle) (s : ℂ) : ℂ :=
  (2*(π:ℂ))^s*(s*hurwitzZetaRegularPart a (1-s)-1)/Complex.Gamma (s+1)

/-- Holomorphy at every weight, including zero and the negative integers. -/
theorem differentiable_lipschitzBoundaryWeight (a : UnitAddCircle) :
    Differentiable ℂ (lipschitzBoundaryWeight a) := by
  have hb : 2*(π:ℂ)≠0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  intro s
  have hd := (differentiable_hurwitzZetaRegularPart a (1-s)).comp s
    (show DifferentiableAt ℂ (fun w : ℂ => 1-w) s by fun_prop)
  have hG : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma (w+1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma (s+1)).comp (f:=fun w : ℂ => w+1) s (differentiableAt_id.add_const (1:ℂ))
  unfold lipschitzBoundaryWeight
  simp only [div_eq_mul_inv]
  exact ((differentiableAt_id.const_cpow (Or.inl hb)).mul ((differentiableAt_id.mul hd).sub_const 1)).mul hG

/-- At nonzero weights the boundary interpolation is the reflected Hurwitz
value times the reciprocal gamma factor and the Fourier scaling. -/
theorem lipschitzBoundaryWeight_eq_hurwitz (a : UnitAddCircle) {s : ℂ} (hs : s≠0) :
    lipschitzBoundaryWeight a s=(2*(π:ℂ))^s*(hurwitzZeta a (1-s)/Complex.Gamma s) := by
  have hn : 1-s≠1 := by intro e;apply hs;linear_combination -e
  rw [lipschitzBoundaryWeight,Complex.Gamma_add_one s hs,hurwitzZeta_eq_pole_add_regularPart a hn,
    show 1-s-1= -s by ring,inv_neg]
  by_cases hg : Complex.Gamma s=0
  · simp [hg]
  · field_simp;ring

/-- The removable value of the boundary interpolation at weight zero is -1,
independently of the shift. -/
theorem lipschitzBoundaryWeight_zero (a : UnitAddCircle) : lipschitzBoundaryWeight a 0= -1 := by
  simp [lipschitzBoundaryWeight]

/-- The first positive weight gives a linear function of the shift. -/
theorem lipschitzBoundaryWeight_one {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) :
    lipschitzBoundaryWeight a 1=2*(π:ℂ)*(1/2-(a:ℂ)) := by
  simp [lipschitzBoundaryWeight_eq_hurwitz _ one_ne_zero,hurwitzZeta_at_zero ha]

/-- The entire interpolation agrees with the convergent two-sided lattice
sum at zero coordinate on its original half-plane. -/
theorem lipschitzBoundaryWeight_eq_regularPart {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 1<s.re) :
    lipschitzBoundaryWeight a s=lipschitzRegularPart a s 0 := by
  have hn : s≠0 := by intro e;subst s;norm_num at hs
  have hn' : s≠1 := by intro e;subst s;norm_num at hs
  have hb : 2*(π:ℂ)≠0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [lipschitzBoundaryWeight_eq_hurwitz _ hn,hurwitzZeta_div_gamma_of_lipschitz ha hn (Or.inl hn'),
    hurwitzFourierFactor,lipschitzRegularPart_zero a hs,Complex.cpow_neg,←mul_assoc,
    mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hb)),one_mul]

end AnalyticNumberTheory.RiemannZeta
