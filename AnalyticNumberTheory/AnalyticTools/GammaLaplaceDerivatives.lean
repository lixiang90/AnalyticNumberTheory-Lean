import AnalyticNumberTheory.AnalyticTools.GammaLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Spatial derivatives of the damped gamma density -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.AnalyticTools

/-- First derivative in the positive real variable of the gamma Laplace kernel. -/
def gammaLaplaceDerivative (s z : ℂ) (t : ℝ) :=
  (s-1)*gammaLaplaceKernel (s-1) z t-z*gammaLaplaceKernel s z t

/-- Second spatial derivative, expressed using three consecutive Mellin weights. -/
def gammaLaplaceSecondDerivative (s z : ℂ) (t : ℝ) :=
  (s-1)*(s-2)*gammaLaplaceKernel (s-2) z t-
    2*(s-1)*z*gammaLaplaceKernel (s-1) z t+z^2*gammaLaplaceKernel s z t

/-- Differentiation in the real integration variable at a positive point. -/
theorem hasDerivAt_gammaLaplaceKernel (s z : ℂ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (gammaLaplaceKernel s z) (gammaLaplaceDerivative s z t) t := by
  have hp : HasDerivAt (fun u : ℝ => (u:ℂ)^(s-1)) ((s-1)*(t:ℂ)^(s-1-1)) t := by
    by_cases h : s-1=0
    · simpa [h] using hasDerivAt_const t (1:ℂ)
    · exact hasDerivAt_ofReal_cpow_const ht.ne' h
  have he := (((hasDerivAt_id t).ofReal_comp).const_mul (-z)).cexp
  convert he.mul hp using 1
  · ext u;simp [gammaLaplaceKernel,neg_mul]
  · dsimp [gammaLaplaceKernel,gammaLaplaceDerivative];ring

/-- Differentiating the first derivative gives the three-term expression. -/
theorem hasDerivAt_gammaLaplaceDerivative (s z : ℂ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (gammaLaplaceDerivative s z) (gammaLaplaceSecondDerivative s z t) t := by
  have h := ((hasDerivAt_gammaLaplaceKernel (s-1) z ht).const_mul (s-1)).sub
    ((hasDerivAt_gammaLaplaceKernel s z ht).const_mul z)
  convert h using 1 <;> first | rfl | (unfold gammaLaplaceSecondDerivative gammaLaplaceDerivative; rw [show s-1-1=s-2 by ring]; ring)

/-- Uniform domination of the second derivative, valid for every nonnegative
damping parameter, including its limit at zero. -/
theorem norm_gammaLaplaceSecondDerivative_le (s : ℂ) {ε t : ℝ} (hε : 0≤ε) (ht : 0<t) :
    ‖gammaLaplaceSecondDerivative s (ε:ℂ) t‖≤
      (‖s-1‖*‖s-2‖+2*‖s-1‖+2)*t^(s.re-3) := by
  let y := ε*t
  have hy : 0≤y := mul_nonneg hε ht.le
  have h₀ : Real.exp (-y)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have h₁ : y*Real.exp (-y)≤1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp y]
  have h₂ : y^2*Real.exp (-y)≤2 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := Real.pow_div_factorial_le_exp y hy 2
    norm_num at h;linarith
  have hpow : t^(s.re-2)=t^(s.re-3)*t := by rw [←Real.rpow_add_one ht.ne'];congr 1;ring
  have hpow' : t^(s.re-1)=t^(s.re-3)*t*t := by rw [←hpow,←Real.rpow_add_one ht.ne'];congr 1;ring
  unfold gammaLaplaceSecondDerivative
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  simp only [norm_mul,norm_pow,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg hε,
    norm_gammaLaplaceKernel _ _ ht,Complex.ofReal_re,Complex.sub_re,Complex.one_re,show (2:ℂ).re=2 by norm_num]
  rw [show s.re-2-1=s.re-3 by ring,show s.re-1-1=s.re-2 by ring,hpow',hpow,neg_mul]
  calc
    _ = (‖s-1‖*‖s-2‖*Real.exp (-y)+2*‖s-1‖*(y*Real.exp (-y))+y^2*Real.exp (-y))*t^(s.re-3) := by dsimp [y];ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
      have A := mul_le_mul_of_nonneg_left h₀ (mul_nonneg (norm_nonneg (s-1)) (norm_nonneg (s-2)))
      have B := mul_le_mul_of_nonneg_left h₁ (show 0≤2*‖s-1‖ by positivity)
      linarith only [A,B,h₂]

end AnalyticNumberTheory.AnalyticTools
