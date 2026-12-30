import AnalyticNumberTheory.AnalyticTools.Summation.PoissonCells

/-! # Half weights at the endpoints of a finite Poisson sum -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Symmetric inversion after restriction to an interval. Only limits
from within the interval contribute. A degenerate interval has weight zero. -/
def intervalMidpoint (f : ℝ → ℂ) (a b x : ℝ) : ℂ :=
  ((if a < x ∧ x ≤ b then leftLim f x else 0) +
   (if a ≤ x ∧ x < b then rightLim f x else 0))/2

/-- The left endpoint contributes half the limit from the right. -/
theorem intervalMidpoint_left (f : ℝ → ℂ) {a b : ℝ} (hab : a < b) :
    intervalMidpoint f a b a = rightLim f a / 2 := by simp [intervalMidpoint,hab]

/-- The right endpoint contributes half the limit from the left. -/
theorem intervalMidpoint_right (f : ℝ → ℂ) {a b : ℝ} (hab : a < b) :
    intervalMidpoint f a b b = leftLim f b / 2 := by simp [intervalMidpoint,hab]

/-- Both one-sided limits enter the ordinary midpoint at an interior point. -/
theorem intervalMidpoint_interior (f : ℝ → ℂ) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    intervalMidpoint f a b x = fourierMidpoint f x := by
  simp [intervalMidpoint, fourierMidpoint, hx.1, hx.1.le, hx.2, hx.2.le]

/-- Points outside the closed summation interval have weight zero. -/
theorem intervalMidpoint_outside (f : ℝ → ℂ) {a b x : ℝ} (hx : x ∉ Icc a b) :
    intervalMidpoint f a b x = 0 := by
  have hl : ¬ (a < x ∧ x ≤ b) := fun h => hx ⟨h.1.le,h.2⟩
  have hr : ¬ (a ≤ x ∧ x < b) := fun h => hx ⟨h.1,h.2.le⟩
  simp [intervalMidpoint,hl,hr]

private theorem leftLim_indicator_Icc {a b x : ℝ} {f : ℝ → ℂ}
    (hg : BoundedVariationOn ((Icc a b).indicator f) univ) :
    leftLim ((Icc a b).indicator f) x = if a < x ∧ x ≤ b then leftLim f x else 0 := by
  split_ifs with h
  · obtain ⟨L,hL⟩ := hg.exists_tendsto_left x
    rw [univ_inter] at hL
    rw [leftLim_eq_of_tendsto hL]
    symm
    apply leftLim_eq_of_tendsto
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.1)]
      with t (ht : t < x) (hat : a < t)
    exact indicator_of_mem (show t ∈ Icc a b from ⟨hat.le, ht.le.trans h.2⟩) f
  · apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    by_cases hax : a < x
    · have hbx := lt_of_not_ge fun hxb => h ⟨hax,hxb⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hbx)] with t (ht : b < t)
      exact (indicator_of_notMem (show t ∉ Icc a b from fun ht' => ht.not_ge ht'.2) f).symm
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
      exact (indicator_of_notMem (show t ∉ Icc a b from fun ht' => hax (ht'.1.trans_lt ht)) f).symm

private theorem rightLim_indicator_Icc {a b x : ℝ} {f : ℝ → ℂ}
    (hg : BoundedVariationOn ((Icc a b).indicator f) univ) :
    rightLim ((Icc a b).indicator f) x = if a ≤ x ∧ x < b then rightLim f x else 0 := by
  split_ifs with h
  · obtain ⟨R,hR⟩ := hg.exists_tendsto_right x
    rw [univ_inter] at hR
    rw [rightLim_eq_of_tendsto hR]
    symm
    apply rightLim_eq_of_tendsto
    apply hR.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.2)]
      with t (ht : x < t) (htb : t < b)
    exact indicator_of_mem (show t ∈ Icc a b from ⟨h.1.trans ht.le,htb.le⟩) f
  · apply rightLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    by_cases hxb : x < b
    · have hxa := lt_of_not_ge fun hax => h ⟨hax,hxb⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxa)] with t (ht : t < a)
      exact (indicator_of_notMem (show t ∉ Icc a b from fun ht' => ht.not_ge ht'.1) f).symm
    · filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
      exact (indicator_of_notMem (show t ∉ Icc a b from fun ht' => hxb (ht.trans_le ht'.2)) f).symm

/-- Taking the full Fourier midpoint of the zero extension gives exactly
the endpoint convention for finite Poisson summation. -/
theorem fourierMidpoint_zeroExtension {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hv : BoundedVariationOn f (Icc a b)) (x : ℝ) :
    fourierMidpoint ((Icc a b).indicator f) x = intervalMidpoint f a b x := by
  have hg := boundedVariationOn_zeroExtension hab hv
  rw [fourierMidpoint, intervalMidpoint, leftLim_indicator_Icc hg, rightLim_indicator_Icc hg]

end AnalyticNumberTheory.AnalyticTools.Summation
