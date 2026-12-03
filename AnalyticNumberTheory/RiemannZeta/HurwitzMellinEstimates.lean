import AnalyticNumberTheory.RiemannZeta.HurwitzMellinKernel
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The simple pole and decay of the geometric Hurwitz kernel -/

noncomputable section
open Set Filter Real Complex MeasureTheory Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The residue of the Hurwitz Mellin kernel at the origin is one for
every real shift. -/
theorem hurwitzMellinKernel_residue (a : ℝ) :
    Tendsto (fun z : ℂ => z*hurwitzMellinKernel a z) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun z : ℂ => 1-Complex.exp (-z)) 1 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).neg.cexp).const_sub (1:ℂ))
  have hden : Tendsto (fun z : ℂ => (1-Complex.exp (-z))/z) (𝓝[≠] 0) (𝓝 1) := by
    exact hd.tendsto_slope.congr (fun z => by simp [slope_def_field])
  have hn : Tendsto (fun z : ℂ => Complex.exp (-(a:ℂ)*z)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun z : ℂ => Complex.exp (-(a:ℂ)*z)) := by fun_prop
    simpa using (hc.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  have h := hn.div hden one_ne_zero
  rw [div_one] at h
  apply h.congr (fun z => ?_)
  simp only [Pi.div_apply,hurwitzMellinKernel,div_div_eq_mul_div]
  ring

/-- In a punctured disk around zero the Hurwitz kernel is holomorphic
and has the explicit simple-pole bound |z| |K(z)| ≤ 2. -/
theorem exists_hurwitzMellinKernel_disk (a : ℝ) :
    ∃ r : ℝ, 0<r ∧ ∀ z : ℂ, 0<‖z‖ → ‖z‖≤r →
      DifferentiableAt ℂ (hurwitzMellinKernel a) z ∧ ‖z‖*‖hurwitzMellinKernel a z‖≤2 := by
  obtain ⟨δ,hδ,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hurwitzMellinKernel_residue a) 1 one_pos
  refine ⟨δ/2,by positivity,?_⟩
  intro z hz hδz
  have hv := H (show z ∈ ({0}ᶜ : Set ℂ) from norm_pos_iff.mp hz)
    (show dist z 0 < δ by rw [dist_zero_right];linarith)
  have hd : 1-Complex.exp (-z) ≠ 0 := by
    intro he
    simp [hurwitzMellinKernel,he] at hv
  refine ⟨by unfold hurwitzMellinKernel;fun_prop (disch := exact hd),?_⟩
  have h := norm_le_norm_sub_add (z*hurwitzMellinKernel a z) 1
  rw [←dist_eq_norm,norm_one] at h
  rw [←norm_mul];linarith only [h,hv]

/-- There are no kernel poles in the open right half-plane. -/
theorem differentiableAt_hurwitzMellinKernel (a : ℝ) {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ (hurwitzMellinKernel a) z := by
  have h : ‖Complex.exp (-z)‖<1 := by simpa [Complex.norm_exp,Real.exp_lt_one_iff] using hz
  have hd : 1-Complex.exp (-z) ≠ 0 := sub_ne_zero.mpr fun e => by rw [←e,norm_one] at h;exact lt_irrefl _ h
  unfold hurwitzMellinKernel;fun_prop (disch := exact hd)

/-- The ray kernel has exponential type -a at positive infinity. -/
theorem hurwitzMellinKernel_isBigO_atTop (a : ℝ) :
    (fun t : ℝ => hurwitzMellinKernel a t) =O[atTop] (fun t : ℝ => Real.exp (-a*t)) := by
  let d := 1-Real.exp (-1)
  have hd : 0<d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine isBigO_iff.mpr ⟨d⁻¹,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hden : d ≤ ‖1-Complex.exp (-(t:ℂ))‖ := by
    have h := norm_sub_norm_le (1:ℂ) (Complex.exp (-(t:ℂ)))
    rw [norm_one,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re] at h
    exact (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ht)) 1).trans h
  rw [hurwitzMellinKernel,norm_div,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Real.norm_of_nonneg (Real.exp_pos _).le,div_eq_mul_inv,mul_comm d⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hd hden) (Real.exp_pos _).le

/-- Absolute convergence of Γ(s)ζ(s,a)'s Mellin integral throughout its
Dirichlet-series half-plane for every positive shift. -/
theorem integrable_hurwitzMellinKernel {a : ℝ} (ha : 0<a) {s : ℂ} (hs : 1<s.re) :
    IntegrableOn (fun t : ℝ => hurwitzMellinKernel a t*(t:ℂ)^(s-1)) (Ioi 0) := by
  obtain ⟨r,hr,H⟩ := exists_hurwitzMellinKernel_disk a
  have hzero : (fun t : ℝ => hurwitzMellinKernel a t) =O[𝓝[>] 0] fun t : ℝ => t^(-(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t (ht : 0<t) (htr : t<r)
    have ht' : ‖(t:ℂ)‖=t := by simp [abs_of_pos ht]
    have h := (H t (ht'.symm ▸ ht) (ht'.symm ▸ htr.le)).2
    rw [ht'] at h
    rw [Real.rpow_neg_one,Real.norm_of_nonneg (inv_pos.mpr ht).le,←div_eq_mul_inv,le_div_iff₀ ht]
    simpa only [mul_comm] using h
  have hc : ContinuousOn (fun t : ℝ => hurwitzMellinKernel a t) (Ioi 0) := fun t ht =>
    ((differentiableAt_hurwitzMellinKernel a (show 0<(t:ℂ).re from ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hm := mellinConvergent_of_isBigO_rpow_exp ha (hc.locallyIntegrableOn measurableSet_Ioi)
    (hurwitzMellinKernel_isBigO_atTop a) hzero hs
  simpa only [MellinConvergent,smul_eq_mul,mul_comm] using hm

end AnalyticNumberTheory.RiemannZeta
