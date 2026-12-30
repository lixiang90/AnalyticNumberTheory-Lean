import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrating a finite weighted radial count -/

noncomputable section
open MeasureTheory Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The logarithmic contribution of a single radius d, with the jump at zero
removed. At positive d the endpoint is included in the count. -/
def radialLogKernel (d : ℝ) : ℝ → ℝ :=
  if d = 0 then 0 else (Ici d).indicator (fun t => t⁻¹)

private theorem radial_inter {d : ℝ} (hd : 0 < d) (R : ℝ) :
    Ioc 0 R ∩ Ici d = Icc d R :=
  Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hd.trans_le h.1, h.2⟩,h.1⟩⟩

/-- The regularized kernel is integrable even when the radius is zero. -/
theorem integrableOn_radialLogKernel {d : ℝ} (hd : 0 ≤ d) (R : ℝ) :
    IntegrableOn (radialLogKernel d) (Ioc 0 R) := by
  rcases hd.eq_or_lt with h|h
  · simp [← h, radialLogKernel, IntegrableOn]
  simp only [radialLogKernel, h.ne', ↓reduceIte]
  rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
    inter_comm, radial_inter h]
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc d R) :=
    continuousOn_id.inv₀ fun _ ht => (h.trans_le ht.1).ne'
  exact hc.integrableOn_Icc

/-- A point at distance d contributes log(R/d). The center has been removed,
in accordance with the totalized value log(R/0) = 0. -/
theorem integral_radialLogKernel {d R : ℝ} (hd : 0 ≤ d) (hR : d ≤ R) :
    (∫ t in Ioc (0:ℝ) R, radialLogKernel d t) = Real.log (R/d) := by
  rcases hd.eq_or_lt with h|h
  · simp [← h, radialLogKernel]
  simp only [radialLogKernel, h.ne', ↓reduceIte]
  rw [setIntegral_indicator measurableSet_Ici,
    radial_inter h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos h (h.trans_le hR)]

variable {ι : Type*}

/-- The sum of real weights at radii at most t. Repeated radii need no ordering. -/
def radialCount (U : Finset ι) (d w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ U, if d i ≤ t then w i else 0

/-- Subtracting the count at zero isolates precisely the positive jumps. -/
theorem radialCount_sub_div_eq (U : Finset ι) (d w : ι → ℝ) (hd : ∀ i ∈ U, 0 ≤ d i)
    {t : ℝ} (ht : 0 ≤ t) :
    (radialCount U d w t - radialCount U d w 0)/t =
      ∑ i ∈ U, w i * radialLogKernel (d i) t := by
  rw [radialCount, radialCount, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases (hd i hi).eq_or_lt with h|h
  · simp [← h, ht, radialLogKernel]
  · by_cases h' : d i ≤ t <;>
      simp [radialLogKernel, h.ne', h.not_ge, indicator, h', div_eq_mul_inv]

/-- Integration of a signed radial count against dt/t, including integrability
at the lower endpoint. The weights may be positive or negative. -/
theorem radialCount_integral (U : Finset ι) (d w : ι → ℝ) {R : ℝ}
    (h : ∀ i ∈ U, d i ∈ Icc 0 R) :
    IntegrableOn (fun t => (radialCount U d w t - radialCount U d w 0)/t) (Ioc 0 R) ∧
      (∫ t in Ioc (0:ℝ) R, (radialCount U d w t - radialCount U d w 0)/t) =
        ∑ i ∈ U, w i * Real.log (R/d i) := by
  have hi (i : ι) (hU : i ∈ U) :
      Integrable (fun t => w i * radialLogKernel (d i) t) (volume.restrict (Ioc 0 R)) :=
    (integrableOn_radialLogKernel (h i hU).1 R).const_mul _
  have he : EqOn (fun t => (radialCount U d w t - radialCount U d w 0)/t)
      (fun t => ∑ i ∈ U, w i * radialLogKernel (d i) t) (Ioc 0 R) :=
    fun _ ht => radialCount_sub_div_eq U d w (fun i hi => (h i hi).1) ht.1.le
  constructor
  · exact (integrable_finsetSum U hi).congr ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => (he ht).symm)
  · rw [setIntegral_congr_fun measurableSet_Ioc he, integral_finsetSum U hi]
    exact Finset.sum_congr rfl fun i hU => by
      rw [integral_const_mul, integral_radialLogKernel (h i hU).1 (h i hU).2]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
