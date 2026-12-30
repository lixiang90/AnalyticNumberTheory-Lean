import Mathlib.Analysis.SpecificLimits.Normed

/-! # First omitted term bounds for conditionally convergent alternating sums -/

noncomputable section
open Finset Filter
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- For a decreasing real sequence tending to zero the ordered alternating sum
has error bounded by the first omitted term. This statement does not require
unconditional summability or use the unordered infinite sum. -/
theorem exists_alternating_limit_with_error {w : ℕ → ℝ}
    (hw : Antitone w) (ht : Tendsto w atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun n => ∑ k ∈ range n, (-1)^k * w k) atTop (𝓝 L) ∧
      ∀ n : ℕ, |L - ∑ k ∈ range n, (-1)^k * w k| ≤ w n := by
  obtain ⟨L,hL⟩ := hw.tendsto_alternating_series_of_tendsto_zero ht
  have hlow := hw.alternating_series_le_tendsto hL
  have hupp := hw.tendsto_le_alternating_series hL
  refine ⟨L,hL,fun n => ?_⟩
  obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
  · have hu := hupp k
    rw [sum_range_succ,show (-1:ℝ)^(2*k)=1 by simp,one_mul] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr (hlow k))]
    exact sub_le_iff_le_add'.mpr hu
  · have hl := hlow (k+1)
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,pow_succ,
      show (-1:ℝ)^(2*k)=1 by simp,one_mul,neg_one_mul,← sub_eq_add_neg] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr (hupp k)),neg_sub]
    exact sub_le_comm.mp hl

end AnalyticNumberTheory.AnalyticTools.Summation
