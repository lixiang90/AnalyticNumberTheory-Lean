import AnalyticNumberTheory.RiemannZeta.HurwitzMellinEstimates

/-! # Removing the reciprocal singularity of the geometric Hurwitz kernel -/

noncomputable section
open Complex Real Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- For every shift between zero and one the difference between the geometric
Hurwitz kernel and 1/t has modulus at most one on the entire positive ray. -/
theorem norm_hurwitzMellinKernel_sub_inv_le_one {a t : ℝ} (ha : a∈Icc (0:ℝ) 1) (ht : 0<t) :
    ‖hurwitzMellinKernel a t-(t:ℂ)⁻¹‖≤1 := by
  let d := 1-Real.exp (-t)
  have hd : 0<d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hdt : d≤t := by dsimp [d];linarith [Real.add_one_le_exp (-t)]
  have hlo : Real.exp (-t)/d≤t⁻¹ := by
    rw [←one_div,div_le_div_iff₀ hd ht,one_mul]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    dsimp [d];linarith only [h]
  have hhi : t⁻¹≤1/d := by rw [one_div];exact inv_anti₀ hd hdt
  have ha₀ : Real.exp (-t)≤Real.exp (-a*t) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) ht.le])
  have ha₁ : Real.exp (-a*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.1 ht.le])
  have hwidth : 1/d-Real.exp (-t)/d=1 := by rw [←sub_div];exact div_self hd.ne'
  have hl := div_le_div_of_nonneg_right ha₀ hd.le
  have hh := div_le_div_of_nonneg_right ha₁ hd.le
  have hcast : hurwitzMellinKernel a t-(t:ℂ)⁻¹=((Real.exp (-a*t)/d-t⁻¹:ℝ):ℂ) := by
    simp only [hurwitzMellinKernel,d,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_inv]
  rw [hcast,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hlo,hhi,hwidth,hl,hh]

/-- Subtraction of the reciprocal kernel only on (0,1], retaining exponential
decay at infinity and a bounded kernel at zero. -/
def hurwitzMellinCutoffKernel (a t : ℝ) : ℂ :=
  hurwitzMellinKernel a t-(Ioc (0:ℝ) 1).indicator (fun u : ℝ => (u:ℂ)⁻¹) t

/-- The cutoff Mellin transform is absolutely convergent and holomorphic on
Re s > 0, including s=1. -/
theorem hurwitzMellinCutoffKernel_properties {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 0<s.re) :
    MellinConvergent (hurwitzMellinCutoffKernel a) s ∧ DifferentiableAt ℂ (mellin (hurwitzMellinCutoffKernel a)) s := by
  have h₁ : LocallyIntegrableOn (fun t : ℝ => hurwitzMellinKernel a t) (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    intro t ht
    exact ((differentiableAt_hurwitzMellinKernel a (show 0<(t:ℂ).re from ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have h₂ : LocallyIntegrableOn (fun t : ℝ => (t:ℂ)⁻¹) (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    intro t ht
    exact (Complex.continuous_ofReal.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))).continuousWithinAt
  have hi : LocallyIntegrableOn (hurwitzMellinCutoffKernel a) (Ioi 0) := by
    apply h₁.sub
    intro t ht
    obtain ⟨U,hU,H⟩ := h₂ t ht
    exact ⟨U,hU,H.indicator measurableSet_Ioc⟩
  have ht : hurwitzMellinCutoffKernel a =O[atTop] fun t => Real.exp (-a*t) := by
    apply (hurwitzMellinKernel_isBigO_atTop a).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    simp [hurwitzMellinCutoffKernel,Set.indicator_of_notMem (s:=Ioc (0:ℝ) 1) (by simp [ht.not_ge] : t∉Ioc 0 1)]
  have hb : hurwitzMellinCutoffKernel a =O[𝓝[>] 0] fun t : ℝ => t^(-(0:ℝ)) := by
    refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with t (ht : 0<t) (ht' : t<1)
    simpa only [hurwitzMellinCutoffKernel,indicator_of_mem (show t∈Ioc 0 1 from ⟨ht,ht'.le⟩),neg_zero,
      Real.rpow_zero,norm_one,one_mul] using norm_hurwitzMellinKernel_sub_inv_le_one ⟨ha.1.le,ha.2⟩ ht
  exact ⟨mellinConvergent_of_isBigO_rpow_exp ha.1 hi ht hb hs,mellin_differentiableAt_of_isBigO_rpow_exp ha.1 hi ht hb hs⟩

end AnalyticNumberTheory.RiemannZeta
