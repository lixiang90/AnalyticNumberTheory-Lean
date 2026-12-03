import AnalyticNumberTheory.AnalyticTools.ShiftedGaussianReciprocity
import AnalyticNumberTheory.AnalyticTools.SplitMellinFunctionalEquation
import AnalyticNumberTheory.RiemannZeta.FunctionalEquation

/-! # The symmetric theta integral for Riemann's entire xi function -/

noncomputable section
open Set Complex MeasureTheory HurwitzZeta
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- The Mellin integral on t > 1 of the Gaussian theta series with its
constant term removed. The Mellin parameter is s/2. -/
def thetaUpperIntegral (s : ℂ) : ℂ :=
  upperMellin (fun t => (evenKernel 0 t : ℂ)-1) (s/2)

/-- Absolute convergence of the theta integral on t > 1 at every
complex argument, including the poles of completed zeta. -/
theorem integrable_thetaUpperIntegral (s : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^(s/2-1)*((evenKernel 0 t : ℂ)-1)) (Ioi 1) := by
  simpa only [hurwitzEvenFEPair,Function.comp_apply,ite_true,smul_eq_mul] using
    integrable_upper_mellin_kernel (hurwitzEvenFEPair 0) (s/2)

/-- At any real shift modulo one, the entire part of completed even
Hurwitz zeta is the sum of a translated Gaussian integral and its
Fourier-phase integral with reflected parameter, divided by two. -/
theorem completedHurwitzZetaEven₀_eq_theta_pair (a : UnitAddCircle) (s : ℂ) :
    completedHurwitzZetaEven₀ a s =
      (upperMellin (fun t => (evenKernel a t : ℂ)-(if a=0 then 1 else 0)) (s/2) +
        upperMellin (fun t => (cosKernel a t : ℂ)-1) ((1-s)/2))/2 := by
  rw [completedHurwitzZetaEven₀,regularized_mellin_eq_upper_pair]
  simp only [hurwitzEvenFEPair,Function.comp_apply,one_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (1/2:ℂ)-s/2=(1-s)/2 by ring]

/-- The entire part of completed zeta is the average of the two upper
theta integrals at s and 1-s, obtained by Poisson inversion below one. -/
theorem completedRiemannZeta₀_eq_theta_pair (s : ℂ) :
    completedRiemannZeta₀ s = (thetaUpperIntegral s+thetaUpperIntegral (1-s))/2 := by
  simpa only [completedRiemannZeta₀,ite_true,←evenKernel_eq_cosKernel_of_zero,thetaUpperIntegral]
    using completedHurwitzZetaEven₀_eq_theta_pair 0 s

/-- Riemann's xi function as one absolutely convergent, symmetric
theta integral, valid on the entire complex plane. -/
theorem xi_eq_theta_integral (s : ℂ) :
    xi s = 1/2+s*(s-1)/4 * ∫ t : ℝ in Ioi 1,
      ((t : ℂ)^(s/2-1)+(t : ℂ)^((1-s)/2-1))*((evenKernel 0 t : ℂ)-1) := by
  have he : thetaUpperIntegral s+thetaUpperIntegral (1-s) = ∫ t : ℝ in Ioi 1,
      ((t : ℂ)^(s/2-1)+(t : ℂ)^((1-s)/2-1))*((evenKernel 0 t : ℂ)-1) := by
    simp only [thetaUpperIntegral,upperMellin,smul_eq_mul]
    rw [←integral_add (integrable_thetaUpperIntegral s) (integrable_thetaUpperIntegral (1-s))]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (add_mul _ _ _).symm
  rw [xi,completedRiemannZeta₀_eq_theta_pair,he]
  ring

/-- The functional equation follows by interchanging the two powers
in the theta integral. -/
theorem xi_functional_equation_by_poisson (s : ℂ) : xi (1-s)=xi s := by
  rw [xi_eq_theta_integral,xi_eq_theta_integral,sub_sub_cancel]
  simp_rw [add_comm ((_:ℂ)^((1-s)/2-1)) ((_:ℂ)^(s/2-1))]
  ring

end AnalyticNumberTheory.RiemannZeta
