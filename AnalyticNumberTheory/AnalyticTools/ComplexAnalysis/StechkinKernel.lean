import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Stechkin positivity for a pair of reflected poles -/

noncomputable section

open Complex Real
open scoped ComplexConjugate

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The rightward shift in Stechkin's difference of logarithmic derivatives. -/
def stechkinShift (σ : ℝ) : ℝ := (1+Real.sqrt (1+4*σ^2))/2

/-- The shifted abscissa satisfies x(x−1)=σ² and lies more than one half
to the right of the original abscissa. -/
theorem stechkinShift_spec (σ : ℝ) :
    stechkinShift σ*(stechkinShift σ-1)=σ^2 ∧ σ+1/2<stechkinShift σ := by
  have h := Real.sq_sqrt (show 0≤1+4*σ^2 by positivity)
  have h' := Real.lt_sqrt_of_sq_lt (show (2*σ)^2<1+4*σ^2 by nlinarith)
  dsimp only [stechkinShift]
  constructor <;> nlinarith only [h,h']

/-- The sum of the real simple-pole kernels for real parts β and 1−β at
a common displacement u in height. -/
def reflectedPoleKernel (σ β u : ℝ) : ℝ :=
  (σ-β)/((σ-β)^2+u^2)+(σ-1+β)/((σ-1+β)^2+u^2)

/-- The reflected real kernel is the real logarithmic derivative of the pair
of linear factors at ρ and 1−conj(ρ). -/
theorem reflectedPoleKernel_eq_re_inv (s ρ : ℂ) :
    reflectedPoleKernel s.re ρ.re (s.im-ρ.im) =
      ((s-ρ)⁻¹).re+((s-(1-conj ρ))⁻¹).re := by
  simp only [reflectedPoleKernel,Complex.inv_re,Complex.normSq_apply,sub_re,sub_im,
    one_re,one_im,conj_re,conj_im,zero_sub,neg_neg,←sq]
  rw [show s.re-(1-ρ.re)=s.re-1+ρ.re by ring]

private theorem pair_fraction_upper {a b y : ℝ} (ha : 0<a) (hb : 0<b) (hy : 0≤y) :
    a/(a^2+y)+b/(b^2+y) ≤ (a+b)/(a*b+y) := by
  have hA : 0<a^2+y := by positivity
  have hB : 0<b^2+y := by positivity
  have hP : 0<a*b+y := by positivity
  calc
    _ = (a+b)*(a*b+y)/((a^2+y)*(b^2+y)) := by field_simp; ring
    _ ≤ _ := (div_le_div_iff₀ (mul_pos hA hB) hP).mpr (by
      nlinarith only [mul_nonneg (mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b))) hy])

/-- Stechkin's paired-pole inequality holds throughout the closed critical
strip. The weight 1/√5 works simultaneously for all σ>1 and all heights. -/
theorem stechkin_reflected_kernel_le {σ β : ℝ} (hσ : 1<σ) (hβ : β∈Set.Icc (0:ℝ) 1) (u : ℝ) :
    (1/Real.sqrt 5)*reflectedPoleKernel (stechkinShift σ) β u ≤ reflectedPoleKernel σ β u := by
  let v := stechkinShift σ
  have hv := stechkinShift_spec σ
  have hv' : σ+1/2<v := hv.2
  have hr : v*(v-1)=σ^2 := hv.1
  obtain ⟨hβ₀,hβ₁⟩ := hβ
  have hσ₀ : 0<σ := by linarith
  have hD : 0<σ^2+u^2 := by positivity
  have ha : 0<σ-β := by linarith
  have hb : 0<σ-1+β := by linarith
  have hk : (2*σ-1)/(σ^2+u^2) ≤ reflectedPoleKernel σ β u := by
    have h₁ := div_le_div_of_nonneg_left ha.le (show 0<(σ-β)^2+u^2 by positivity)
      (show (σ-β)^2+u^2≤σ^2+u^2 by nlinarith only [sq_le_sq' (by linarith : -σ≤σ-β) (by linarith : σ-β≤σ)])
    have h₂ := div_le_div_of_nonneg_left hb.le (show 0<(σ-1+β)^2+u^2 by positivity)
      (show (σ-1+β)^2+u^2≤σ^2+u^2 by nlinarith only [sq_le_sq' (by linarith : -σ≤σ-1+β) (by linarith : σ-1+β≤σ)])
    rw [show 2*σ-1=(σ-β)+(σ-1+β) by ring,add_div]
    exact add_le_add h₁ h₂
  have hA : 0<v-β := by linarith
  have hB : 0<v-1+β := by linarith
  have hprod : σ^2≤(v-β)*(v-1+β) := by nlinarith only [hr,mul_nonneg hβ₀ (sub_nonneg.mpr hβ₁)]
  have hshift : reflectedPoleKernel v β u ≤ (2*v-1)/(σ^2+u^2) := by
    refine (pair_fraction_upper hA hB (sq_nonneg u)).trans ?_
    rw [show v-β+(v-1+β)=2*v-1 by ring]
    exact div_le_div_of_nonneg_left (by linarith) hD (by linarith)
  have hroot : 2*v-1 ≤ Real.sqrt 5*(2*σ-1) := by
    have he : 2*v-1=Real.sqrt (1+4*σ^2) := by dsimp [v,stechkinShift]; ring
    rw [he]
    apply (Real.sqrt_le_left (by positivity [show 0<2*σ-1 by linarith])).mpr
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith only [mul_nonneg (show 0≤4*σ-1 by linarith) (sub_nonneg.mpr hσ.le)]
  have hw : 0<Real.sqrt 5 := by positivity
  calc
    _ ≤ (1/Real.sqrt 5)*((2*v-1)/(σ^2+u^2)) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = ((2*v-1)/Real.sqrt 5)/(σ^2+u^2) := by ring
    _ ≤ (2*σ-1)/(σ^2+u^2) := div_le_div_of_nonneg_right
      ((div_le_iff₀ hw).mpr (by linarith only [hroot])) hD.le
    _ ≤ _ := hk

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
