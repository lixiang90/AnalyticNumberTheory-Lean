import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Holomorphic parameters in integrals of geometric kernels -/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- A positive lower bound on |1-zu| persists uniformly under small changes
of z when |u| has a fixed upper bound. -/
theorem geometric_denominator_nearby {z w u : ℂ} {d M : ℝ} (hd : 0<d) (hM : 0≤M)
    (hu : ‖u‖≤M) (h : d≤‖1-z*u‖) (hw : w∈Metric.ball z (d/(2*(M+1)))) :
    d/2≤‖1-w*u‖ := by
  have hdist : ‖w-z‖<d/(2*(M+1)) := by simpa only [Metric.mem_ball,dist_eq_norm] using hw
  have he : ‖(w-z)*u‖≤d/2 := calc
    ‖(w-z)*u‖ = ‖w-z‖*‖u‖ := norm_mul _ _
    _ ≤ (d/(2*(M+1)))*(M+1) := mul_le_mul hdist.le (by linarith) (norm_nonneg _) (by positivity)
    _ = d/2 := by field_simp [show M+1≠0 by positivity]
  have ht := (show d≤‖(1-w*u)+(w-z)*u‖ by convert h using 2;ring).trans (norm_add_le ..)
  linarith

/-- The parameter derivative of zu/(1-zu), with the spatial factor u held fixed. -/
theorem hasDerivAt_geometricQuotient (z u : ℂ) (hn : 1-z*u≠0) :
    HasDerivAt (fun w : ℂ => w*u/(1-w*u)) (u/(1-z*u)^2) z := by
  have h := (hasDerivAt_id z).mul_const u
  apply (h.div ((hasDerivAt_const z (1:ℂ)).sub h) hn).congr_deriv
  simp only [Pi.sub_apply,id_eq,one_mul,zero_sub]
  congr 1
  ring

/-- Differentiation under an integral of W(t) zU(t)/(1-zU(t)). The hypotheses
separate absolute integrability of WU from uniform separation of the denominator. -/
theorem hasDerivAt_integral_geometricQuotient {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {W U : α→ℂ} (hW : Measurable W) (hU : Measurable U)
    (hi : Integrable (fun t => ‖W t‖*‖U t‖) μ) {z : ℂ} {d M : ℝ} (hd : 0<d) (hM : 0≤M)
    (hsep : ∀ᵐ t ∂μ,‖U t‖≤M ∧ d≤‖1-z*U t‖) :
    HasDerivAt (fun w : ℂ => ∫ t,W t*(w*U t/(1-w*U t)) ∂μ)
      (∫ t,W t*(U t/(1-z*U t)^2) ∂μ) z := by
  let F (w : ℂ) (t : α) := W t*(w*U t/(1-w*U t))
  let D (w : ℂ) (t : α) := W t*(U t/(1-w*U t)^2)
  have hm (w : ℂ) : Measurable (F w) := by
    dsimp only [F];exact hW.mul ((measurable_const.mul hU).div (measurable_const.sub (measurable_const.mul hU)))
  have hD : Measurable (D z) := by
    dsimp only [D];exact hW.mul (hU.div ((measurable_const.sub (measurable_const.mul hU)).pow_const 2))
  have hF : Integrable (F z) μ := by
    apply ((hi.mul_const ‖z‖).div_const d).mono' (hm z).aestronglyMeasurable
    filter_upwards [hsep] with t ht
    simp only [F,norm_mul,norm_div]
    calc
      _ = (‖W t‖*‖U t‖*‖z‖)/‖1-z*U t‖ := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd ht.2
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D)
    (bound:=fun t => (‖W t‖*‖U t‖)/(d/2)^2) (Metric.ball_mem_nhds z (by positivity : 0<d/(2*(M+1))))
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable) hF hD.aestronglyMeasurable _ (hi.div_const _) _).2
  · filter_upwards [hsep] with t ht w hw
    have hh := geometric_denominator_nearby hd hM ht.1 ht.2 hw
    simp only [D,norm_mul,norm_div,norm_pow,mul_div_assoc]
    rw [←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hh 2)
  · filter_upwards [hsep] with t ht w hw
    have hh := geometric_denominator_nearby hd hM ht.1 ht.2 hw
    exact (hasDerivAt_geometricQuotient w (U t) (norm_pos_iff.mp ((half_pos hd).trans_le hh))).const_mul (W t)

end AnalyticNumberTheory.AnalyticTools
