import AnalyticNumberTheory.AnalyticTools.Summation.FourierSamples
import AnalyticNumberTheory.AnalyticTools.Summation.VariationExtension

/-! # The Dirichlet–Jordan theorem for a centered interval of length one -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped FourierTransform Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Inverting the sinc factor preserves bounded variation on the centered unit interval. -/
theorem boundedVariationOn_inv_poissonWindow :
    BoundedVariationOn (fun t => (poissonWindow t)⁻¹) (Icc (-(1/2:ℝ)) (1/2)) := by
  have h : ContDiffOn ℝ 1 (fun t => (poissonWindow t)⁻¹) (Icc (-(1/2:ℝ)) (1/2)) :=
    contDiff_poissonWindow.contDiffOn.inv fun _ ht => poissonWindow_ne_zero ht
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hK.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _)

/-- Dirichlet–Jordan convergence at the center of a unit interval.
The Fourier coefficients are the integer samples of the transform of
the zero extension. No endpoint matching or continuity at zero is needed. -/
theorem tendsto_centered_fourier_series {f : ℝ → ℂ}
    (hv : BoundedVariationOn f (Icc (-(1/2:ℝ)) (1/2))) :
    Tendsto (symmetricFourierSamples ((Icc (-(1/2:ℝ)) (1/2)).indicator f)) atTop
      (𝓝 ((leftLim f 0 + rightLim f 0)/2)) := by
  let J := Icc (-(1/2:ℝ)) (1/2)
  let W := fun t => (poissonWindow t)⁻¹
  let G := J.indicator (fun t => W t * f t)
  have hG : BoundedVariationOn (fun t => W t * f t) J :=
    boundedVariationOn_inv_poissonWindow.smul hv
  have hGi : Integrable G := integrable_zeroExtension_of_boundedVariation (by norm_num) hG
  have hGv : BoundedVariationOn G univ := boundedVariationOn_zeroExtension (by norm_num) hG
  have he : (fun t => poissonWindow t * G t) = J.indicator f := by
    funext t
    by_cases ht : t ∈ J
    · simp only [G,indicator_of_mem ht,W,← mul_assoc, mul_inv_cancel₀ (poissonWindow_ne_zero ht),
        one_mul]
    · simp [G,ht]
  have hm : J ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hW : Tendsto W (𝓝 0) (𝓝 1) := by
    have hw := (contDiff_poissonWindow.continuous.tendsto 0).inv₀
      (by simp : poissonWindow 0 ≠ 0)
    simpa only [poissonWindow_zero,inv_one] using hw
  have hlim {l : Filter ℝ} (hl : l ≤ 𝓝 0) {z : ℂ} (hz : Tendsto f l (𝓝 z)) :
      Tendsto G l (𝓝 z) := by
    have h := (hW.mono_left hl).mul hz
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [show J ∈ l from hl hm] with t ht
    exact (indicator_of_mem ht (fun y => W y * f y)).symm
  obtain ⟨L,hL⟩ := hv.exists_tendsto_left 0
  obtain ⟨R,hR⟩ := hv.exists_tendsto_right 0
  rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hm)] at hL hR
  have H := tendsto_symmetricFourierSamples_window hGi
    (by norm_num : (-1:ℝ) < 0) zero_lt_one (hGv.mono (subset_univ _))
  rw [he, leftLim_eq_of_tendsto (hlim nhdsWithin_le_nhds hL),
    rightLim_eq_of_tendsto (hlim nhdsWithin_le_nhds hR)] at H
  rwa [leftLim_eq_of_tendsto hL,rightLim_eq_of_tendsto hR]

end AnalyticNumberTheory.AnalyticTools.Summation
