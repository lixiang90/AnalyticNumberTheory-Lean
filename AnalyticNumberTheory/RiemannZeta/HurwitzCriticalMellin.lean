import AnalyticNumberTheory.RiemannZeta.HurwitzSubtractedKernel
import AnalyticNumberTheory.RiemannZeta.HurwitzRegularPart
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The absolutely convergent Hurwitz Mellin formula on the critical strip -/

noncomputable section
open Complex Real Filter Set MeasureTheory HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

private theorem cpow_mul_inv {t : ℝ} (ht : 0<t) (s : ℂ) :
    (t:ℂ)^(s-1)*(t:ℂ)⁻¹=(t:ℂ)^(s-2) := by
  rw [show s-2=(s-1)-1 by ring,Complex.cpow_sub (s-1) 1 (Complex.ofReal_ne_zero.mpr ht.ne'),Complex.cpow_one,div_eq_mul_inv]

private theorem cutoff_right {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 1<s.re) :
    mellin (hurwitzMellinCutoffKernel a) s=Complex.Gamma s*hurwitzZeta a s-(s-1)⁻¹ := by
  have hp : -1<(s-2).re := by simp;linarith
  have hne : s-1≠0 := by intro h;have := congrArg Complex.re h;simp at this;linarith
  have head : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-2)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_cpow' hp)
  have hi : IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun t : ℝ => (t:ℂ)^(s-2))) (Ioi 0) := by
    rwa [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,inter_eq_left.mpr Ioc_subset_Ioi_self]
  have he (t : ℝ) : (t:ℂ)^(s-1)*hurwitzMellinCutoffKernel a t=
      hurwitzMellinKernel a t*(t:ℂ)^(s-1)-(Ioc (0:ℝ) 1).indicator (fun u : ℝ => (u:ℂ)^(s-2)) t := by
    by_cases ht : t∈Ioc (0:ℝ) 1
    · simp only [hurwitzMellinCutoffKernel,indicator_of_mem ht,mul_sub,cpow_mul_inv ht.1];ring
    · simp [hurwitzMellinCutoffKernel,indicator_of_notMem ht,mul_comm]
  have H := mellin_hurwitzMellinKernel ha hs
  simp only [mellin,smul_eq_mul] at H ⊢
  simp_rw [he]
  rw [integral_sub (integrable_hurwitzMellinKernel ha.1 hs) hi,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self,←intervalIntegral.integral_of_le zero_le_one,integral_cpow (Or.inl hp),
    show s-2+1=s-1 by ring]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,Complex.one_cpow,Complex.zero_cpow hne,sub_zero,one_div]
  simpa only [mul_comm] using congrArg (fun x : ℂ => x-(s-1)⁻¹) H

/-- Meromorphic continuation with a unit cutoff: multiplying by s-1 gives a
holomorphic identity on all of Re s > 0, including the former pole at one. -/
theorem hurwitzMellinCutoffKernel_continuation {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 0<s.re) :
    (s-1)*mellin (hurwitzMellinCutoffKernel a) s=
      Complex.Gamma s*(1+(s-1)*hurwitzZetaRegularPart a s)-1 := by
  let U := {z : ℂ | 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (fun z : ℂ => (z-1)*mellin (hurwitzMellinCutoffKernel a) z) U :=
    (show DifferentiableOn ℂ _ U from fun z hz => ((differentiableAt_id.sub_const (1:ℂ)).mul
      (hurwitzMellinCutoffKernel_properties ha hz).2).differentiableWithinAt).analyticOnNhd hU
  have hR : AnalyticOnNhd ℂ (fun z : ℂ => Complex.Gamma z*(1+(z-1)*hurwitzZetaRegularPart a z)-1) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hΓ := Complex.differentiableAt_Gamma z (fun n h => by rw [h] at hz;change 0<(-(n:ℂ)).re at hz;simp at hz;exact (Nat.cast_nonneg (α:=ℝ) n).not_gt hz)
    exact ((hΓ.mul (differentiableAt_const 1 |>.add ((differentiableAt_id.sub_const 1).mul
      (differentiable_hurwitzZetaRegularPart a z)))).sub_const 1).differentiableWithinAt
  have ho : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re;norm_num) _ hs
  apply eventually_of_mem (ho.mem_nhds (show 1<(2:ℂ).re by norm_num))
  intro z hz
  have hn : z≠1 := by intro e;subst z;exact (lt_irrefl (1:ℝ)) hz
  change (z-1)*mellin (hurwitzMellinCutoffKernel a) z=_
  rw [cutoff_right ha hz,hurwitzZeta_eq_pole_add_regularPart a hn]
  field_simp [sub_ne_zero.mpr hn]

/-- On 0 < Re s < 1 subtracting 1/t on the whole ray gives an absolutely
convergent Mellin integral for Γ(s)ζ(s,a). -/
theorem hurwitzZeta_critical_mellin {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hl : 0<s.re) (hr : s.re<1) :
    IntegrableOn (fun t : ℝ => (hurwitzMellinKernel a t-(t:ℂ)⁻¹)*(t:ℂ)^(s-1)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ),(hurwitzMellinKernel a t-(t:ℂ)⁻¹)*(t:ℂ)^(s-1))=
      Complex.Gamma s*hurwitzZeta a s := by
  have hp : (s-2).re< -1 := by simp;linarith
  have hn : s≠1 := by intro e;subst s;norm_num at hr
  have hsub : Ioi (1:ℝ)⊆Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hi : IntegrableOn ((Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ)^(s-2))) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,inter_eq_left.mpr hsub]
    exact integrableOn_Ioi_cpow_of_lt hp zero_lt_one
  have hK := (hurwitzMellinCutoffKernel_properties ha hl).1
  simp only [MellinConvergent,smul_eq_mul] at hK
  have he (t : ℝ) (ht : t∈Ioi (0:ℝ)) : (hurwitzMellinKernel a t-(t:ℂ)⁻¹)*(t:ℂ)^(s-1)=
      (t:ℂ)^(s-1)*hurwitzMellinCutoffKernel a t-(Ioi (1:ℝ)).indicator (fun u : ℝ => (u:ℂ)^(s-2)) t := by
    rcases le_or_gt t 1 with ht' | ht'
    · simp [hurwitzMellinCutoffKernel,indicator_of_mem (show t∈Ioc 0 1 from ⟨ht,ht'⟩),
        indicator_of_notMem (show t∉Ioi 1 from not_lt.mpr ht'),mul_comm]
    · simp only [hurwitzMellinCutoffKernel,indicator_of_mem (show t∈Ioi 1 from ht'),
        indicator_of_notMem (show t∉Ioc 0 1 from fun h => ht'.not_ge h.2),sub_zero,sub_mul,←cpow_mul_inv ht]
      ring
  refine ⟨(hK.sub hi).congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_sub hK hi,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr hsub,integral_Ioi_cpow_of_lt hp zero_lt_one,show s-2+1=s-1 by ring]
  have H := hurwitzMellinCutoffKernel_continuation ha hl
  rw [hurwitzZeta_eq_pole_add_regularPart a hn]
  simp only [mellin,smul_eq_mul] at H
  simp only [Complex.ofReal_one,Complex.one_cpow]
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hn))
  linear_combination H + (1-Complex.Gamma s)*(mul_inv_cancel₀ (sub_ne_zero.mpr hn))

end AnalyticNumberTheory.RiemannZeta
