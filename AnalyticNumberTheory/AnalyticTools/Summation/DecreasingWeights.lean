import Mathlib.Analysis.SpecificLimits.Normed

/-! # Partial sums with decreasing nonnegative weights -/

noncomputable section
open Finset
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- If all vector-valued partial sums up to N have norm at most C, weighting
by a decreasing nonnegative sequence costs at most the first weight. -/
theorem norm_sum_range_antitone_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {w : ℕ → ℝ} (hw : Antitone w) (hw₀ : ∀ n, 0 ≤ w n)
    {C : ℝ} {N : ℕ} (h : ∀ k ≤ N, ‖∑ j ∈ range k, z j‖ ≤ C) :
    ‖∑ j ∈ range N, w j • z j‖ ≤ w 0 * C := by
  cases N with
  | zero =>
    have hC : 0 ≤ C := by simpa using h 0 le_rfl
    simpa using mul_nonneg (hw₀ 0) hC
  | succ n =>
    rw [sum_range_by_parts,Nat.add_sub_cancel]
    apply (norm_sub_le ..).trans
    have hmain : ‖w n • (∑ j ∈ range (n+1), z j)‖ ≤ w n * C := by
      rw [norm_smul,Real.norm_of_nonneg (hw₀ n)]
      exact mul_le_mul_of_nonneg_left (h _ le_rfl) (hw₀ _)
    have hvar : ‖∑ k ∈ range n, (w (k+1) - w k) • (∑ j ∈ range (k+1), z j)‖ ≤
        (w 0 - w n) * C := by
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range n, (w k - w (k+1)) * C := by
          refine sum_le_sum fun k hk => ?_
          have hd := hw (Nat.le_succ k)
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hd),neg_sub]
          exact mul_le_mul_of_nonneg_left (h _ (Nat.succ_le_succ (mem_range.mp hk).le))
            (sub_nonneg.mpr hd)
        _ = _ := by rw [← sum_mul,sum_range_sub']
    exact (add_le_add hmain hvar).trans_eq (by ring)

end AnalyticNumberTheory.AnalyticTools.Summation
