import AnalyticNumberTheory.RiemannZeta.HurwitzMellinEstimates

/-! # Bounds on the odd-pi circles between the poles of the Hurwitz kernel -/

noncomputable section
open Complex Real Set
namespace AnalyticNumberTheory.RiemannZeta

/-- The radius half-way between the Nth and the next positive kernel pole. -/
def hurwitzOuterRadius (N : ℕ) : ℝ := (2*(N:ℝ)+1)*π

/-- In the central strip the odd-pi circle has imaginary part within one
of an odd multiple of pi, so the cosine of its imaginary part is nonpositive. -/
theorem cos_nonpos_on_hurwitzOuterRadius (N : ℕ) {z : ℂ} (hz : ‖z‖=hurwitzOuterRadius N)
    (hx : |z.re|≤1) : Real.cos z.im ≤ 0 := by
  let d := |z.im|-hurwitzOuterRadius N
  have h₁ := Complex.norm_le_abs_re_add_abs_im z
  have h₂ := Complex.abs_im_le_norm z
  rw [hz] at h₁ h₂
  have hd : d ∈ Icc (-(π/2)) (π/2) := by
    dsimp only [d];constructor <;> linarith only [h₁,h₂,hx,Real.two_le_pi]
  have he : |z.im| = d+π+(N:ℝ)*(2*π) := by dsimp only [d,hurwitzOuterRadius];ring
  rw [←Real.cos_abs z.im,he,Real.cos_add_nat_mul_two_pi,Real.cos_add_pi]
  exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc hd)

/-- The reflected exponential quotient controls the left half-plane
including the endpoint shift a=1. -/
theorem hurwitzMellinKernel_reflect (a : ℝ) (z : ℂ) :
    hurwitzMellinKernel a z = -Complex.exp ((1-(a:ℂ))*z)/(1-Complex.exp z) := by
  let u := Complex.exp z
  let v := Complex.exp (-(a:ℂ)*z)
  have hu : u≠0 := Complex.exp_ne_zero _
  rw [hurwitzMellinKernel,show (1-(a:ℂ))*z = z+(-(a:ℂ)*z) by ring,Complex.exp_add,Complex.exp_neg]
  change v/(1-u⁻¹)=-(u*v)/(1-u)
  by_cases h : u=1
  · simp [h]
  · have hn : 1-u⁻¹ ≠ 0 := sub_ne_zero.mpr fun e => h (by simpa using congrArg Inv.inv e.symm)
    have hm := sub_ne_zero.mpr (Ne.symm h)
    field_simp [hu,hn,hm]
    ring

/-- On every odd-pi circle the kernel has one absolute bound valid for
all shifts 0 ≤ a ≤ 1 and all radii, including the first circle. -/
theorem hurwitzMellinKernel_outer_bound : ∃ C : ℝ, 0<C ∧
    ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 → ∀ (N : ℕ) {z : ℂ}, ‖z‖=hurwitzOuterRadius N →
      ‖hurwitzMellinKernel a z‖ ≤ C := by
  let d := 1-Real.exp (-1)
  have hd : 0<d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨max d⁻¹ (Real.exp 1),(inv_pos.mpr hd).trans_le (le_max_left ..),?_⟩
  intro a ha N z hz
  have hden (v : ℂ) (hv : v.re≤ -1) : d ≤ ‖1-Complex.exp v‖ :=
    (sub_le_sub_left (Real.exp_le_exp.mpr hv) 1).trans (Complex.one_sub_rexp_re_le v)
  have hquot (u v : ℂ) (hu : ‖u‖≤1) (hv : v.re≤ -1) : ‖u/(1-Complex.exp v)‖ ≤ d⁻¹ := by
    rw [norm_div,←one_div d]
    exact div_le_div₀ zero_le_one hu hd (hden v hv)
  by_cases hr : 1 ≤ z.re
  · apply (hquot (Complex.exp (-(a:ℂ)*z)) (-z) _ (by simpa using neg_le_neg hr)).trans (le_max_left ..)
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      neg_zero,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.1) (zero_le_one.trans hr)
  by_cases hl : z.re ≤ -1
  · rw [hurwitzMellinKernel_reflect]
    apply (hquot (-Complex.exp ((1-(a:ℂ))*z)) z _ hl).trans (le_max_left ..)
    rw [norm_neg,Complex.norm_exp,Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.sub_im,
      Complex.one_im,Complex.ofReal_im,sub_self,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2) (by linarith)
  have hx : |z.re|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc := cos_nonpos_on_hurwitzOuterRadius N hz hx
  have hre : 1 ≤ (1-Complex.exp (-z)).re := by
    rw [Complex.sub_re,Complex.one_re,Complex.exp_re,Complex.neg_im,Real.cos_neg]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-z).re).le hc]
  have hpos := hre.trans (Complex.re_le_norm _)
  apply le_trans _ (le_max_right ..)
  rw [hurwitzMellinKernel,norm_div]
  apply (div_le_self (norm_nonneg _) hpos).trans
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero]
  nlinarith only [mul_nonneg ha.1 (show 0≤z.re+1 by linarith),ha.2]

end AnalyticNumberTheory.RiemannZeta
