import Mathlib.Analysis.Complex.MeanValue

/-! # Taylor coefficients as circular averages and cancellation of conjugate modes -/

noncomputable section
open Metric Complex Set
open scoped ComplexConjugate
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- Cauchy's formula for Taylor coefficients written as a circular mean. -/
theorem circleAverage_div_sub_pow (k : ℕ) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) :
    Real.circleAverage (fun z => f z / (z-c)^k) c R =
      iteratedDeriv k f c / (k.factorial:ℂ) := by
  have he : (fun z => (z-c)⁻¹ • (f z / (z-c)^k)) =
      (fun z => (1/(z-c)^(k+1)) • f z) := by
    funext z
    simp only [smul_eq_mul, div_eq_mul_inv, pow_succ, mul_inv_rev]
    ring
  rw [Real.circleAverage_eq_circleIntegral hR.ne', he,
    hf.circleIntegral_one_div_sub_center_pow_smul hR k, smul_eq_mul, smul_eq_mul]
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [I_ne_zero]

/-- The functions used in coefficient averages are integrable on each positive circle. -/
theorem circleIntegrable_div_sub_pow (k : ℕ) (hR : 0 < R)
    (hf : ContinuousOn f (sphere c R)) :
    CircleIntegrable (fun z => f z / (z-c)^k) c R := by
  refine ContinuousOn.circleIntegrable hR.le (hf.div (by fun_prop) ?_)
  intro z hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_sphere hz hR.ne'))

/-- Restricting continuity on the closed disk to its boundary. -/
theorem continuousOn_sphere_of_diffContOnCl (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) : ContinuousOn f (sphere c R) := by
  have hc := hf.continuousOn
  rw [closure_ball c hR.ne'] at hc
  exact hc.mono sphere_subset_closedBall

/-- At every positive order the conjugate of a holomorphic function has zero
coefficient in the mean used by Cauchy's formula. -/
theorem circleAverage_conj_div_sub_pow {k : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) :
    Real.circleAverage (fun z => conj (f z) / (z-c)^k) c R = 0 := by
  let g := fun z : ℂ => (z-c)^k * f z
  have hg : DiffContOnCl ℂ g (ball c R) :=
    ⟨((differentiable_id.sub_const c).pow k).differentiableOn.mul hf.differentiableOn,
      ((continuous_id.sub continuous_const).pow k).continuousOn.mul hf.continuousOn⟩
  have hm : Real.circleAverage g c R = 0 := by
    have hg' : DiffContOnCl ℂ g (ball c |R|) := by rwa [abs_of_pos hR]
    rw [hg'.circleAverage]
    simp [g, zero_pow hk.ne']
  have hi := (continuousOn_sphere_of_diffContOnCl hR hg).circleIntegrable hR.le
  have he : EqOn (fun z => conj (f z)/(z-c)^k)
      (fun z => (((R:ℂ)^2)^k)⁻¹ • (conjCLE.toContinuousLinearMap ∘ g) z) (sphere c |R|) := by
    intro z hz
    rw [abs_of_pos hR] at hz
    have hn : ‖z-c‖ = R := mem_sphere_iff_norm.mp hz
    have hd : (z-c)*conj (z-c) = (R:ℂ)^2 := by
      rw [mul_conj, normSq_eq_norm_sq, hn, ofReal_pow]
    have hzc : z-c ≠ 0 := norm_ne_zero_iff.mp (hn ▸ hR.ne')
    change conj (f z)/(z-c)^k = _ * conj ((z-c)^k * f z)
    rw [map_mul, map_pow, ← hd, mul_pow]
    have hconj : conj (z-c) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hzc
    field_simp [hzc, hconj]
  rw [Real.circleAverage_congr_sphere he, Real.circleAverage_fun_smul,
    conjCLE.toContinuousLinearMap.circleAverage_comp_comm hi, hm, map_zero, smul_zero]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
