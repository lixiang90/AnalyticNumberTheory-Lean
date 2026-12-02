import AnalyticNumberTheory.AnalyticTools.Summation.LinearPrefixWeights

/-! # Multiplicities of differences in a finite interval

For an even array the two off-diagonal triangles give equal sums.
If the weight at zero vanishes the double difference sum is twice the
usual triangular partial sum, at every interval length.
-/

noncomputable section

open Finset

namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {q : ℕ} {R : Type*} [Ring R]

private theorem sum_backward_interval (F : ZMod q → R) (N : ℕ) :
    (∑ j ∈ range N, F ((N : ZMod q)-(j : ZMod q))) = ∑ n ∈ Icc 1 N, F n := by
  refine sum_bij (fun j _ => N-j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩
  · intro i hi j hj he
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    exact ⟨N-n, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Nat.cast_sub (mem_range.mp hj).le]

/-- For an even weight that vanishes at zero, counting ordered differences gives twice the triangular sum. -/
theorem sum_interval_differences_even (F : ZMod q → R) (heven : ∀ a, F (-a) = F a) (hz : F 0 = 0) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, F ((i : ZMod q)-(j : ZMod q))) =
      2*∑ n ∈ Icc 1 N, ((N : R)-(n : R))*F n := by
  rw [sum_linearWeight_eq_sum_prefix]
  induction N with
  | zero => simp
  | succ N ih =>
    have hsym (i : ℕ) : F ((i : ZMod q)-(N : ZMod q)) = F ((N : ZMod q)-(i : ZMod q)) := by
      rw [← neg_sub, heven]
    simp only [sum_range_succ, sum_add_distrib, sub_self, hz, add_zero, hsym, sum_backward_interval, ih]
    noncomm_ring

end AnalyticNumberTheory.AnalyticTools.Summation
