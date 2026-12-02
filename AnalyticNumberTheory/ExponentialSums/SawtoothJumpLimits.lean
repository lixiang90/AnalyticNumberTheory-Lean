import AnalyticNumberTheory.ExponentialSums.SawtoothSineLimits
import Mathlib.Topology.Order.LeftRightLim

/-! # One-sided limits of the translated sawtooth

At an integer the ordinary fractional part is right-continuous and has
left limit one. At all other points it is continuous. Both statements
survive translation and hence apply to sums over a residue mesh.
-/

noncomputable section

open Filter Function Set AnalyticNumberTheory.AnalyticTools.Summation
open scoped Topology

namespace AnalyticNumberTheory.ExponentialSums

private theorem continuousAt_sawtooth_of_nonintegral {x : ℝ} (hx : ¬ ∃ n : ℤ, x = n) :
    ContinuousAt sawtooth x :=
  (continuousAt_fract (fun h => hx ⟨⌊x⌋, h⟩)).sub continuousAt_const

/-- The right-hand limit of a translated sawtooth is its assigned value, even at a jump. -/
theorem tendsto_sawtooth_sub_right (y r : ℝ) :
    Tendsto (fun t => sawtooth (t-r)) (𝓝[>] y) (𝓝 (sawtooth (y-r))) := by
  have htrans : Tendsto (fun t : ℝ => t-r) (𝓝[>] y) (𝓝[>] (y-r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (fun t : ℝ => t-r) by fun_prop).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : y < t) using sub_lt_sub_right ht r
  refine (show Tendsto sawtooth (𝓝[>] (y-r)) (𝓝 _) from ?_).comp htrans
  by_cases h : ∃ n : ℤ, y-r = n
  · obtain ⟨n, hn⟩ := h
    rw [hn, sawtooth_intCast]
    change Tendsto (fun x : ℝ => Int.fract x - 1/2) _ _
    have hf := (tendsto_fract_right' (α := ℝ) n).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa only [sawtooth, zero_sub, neg_div] using hf.sub (tendsto_const_nhds (x := (1/2 : ℝ)))
  · exact (continuousAt_sawtooth_of_nonintegral h).continuousWithinAt

/-- The left-hand value of a translated sawtooth is twice its midpoint value minus its right-hand value. -/
theorem tendsto_sawtooth_sub_left (y r : ℝ) :
    Tendsto (fun t => sawtooth (t-r)) (𝓝[<] y)
      (𝓝 (2*midpointSawtooth (y-r)-sawtooth (y-r))) := by
  have htrans : Tendsto (fun t : ℝ => t-r) (𝓝[<] y) (𝓝[<] (y-r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (fun t : ℝ => t-r) by fun_prop).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < y) using sub_lt_sub_right ht r
  refine (show Tendsto sawtooth (𝓝[<] (y-r)) (𝓝 _) from ?_).comp htrans
  by_cases h : ∃ n : ℤ, y-r = n
  · obtain ⟨n, hn⟩ := h
    rw [hn, midpointSawtooth_intCast, sawtooth_intCast]
    change Tendsto (fun x : ℝ => Int.fract x - 1/2) _ _
    convert (tendsto_fract_left' (α := ℝ) n).sub (tendsto_const_nhds (x := (1/2 : ℝ))) using 1
    norm_num
  · rw [midpointSawtooth, ite_eq_right h, show 2*sawtooth (y-r)-sawtooth (y-r) = sawtooth (y-r) by ring]
    exact (continuousAt_sawtooth_of_nonintegral h).continuousWithinAt

/-- The midpoint convention equals the average of the actual two one-sided limits. -/
theorem midpointSawtooth_eq_limits (x : ℝ) :
    midpointSawtooth x = (leftLim sawtooth x + rightLim sawtooth x)/2 := by
  have hl := tendsto_sawtooth_sub_left x 0
  have hr := tendsto_sawtooth_sub_right x 0
  simp only [sub_zero] at hl hr
  rw [leftLim_eq_of_tendsto hl, rightLim_eq_of_tendsto hr]
  ring

end AnalyticNumberTheory.ExponentialSums
