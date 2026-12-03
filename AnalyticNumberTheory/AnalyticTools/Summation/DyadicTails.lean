import AnalyticNumberTheory.AnalyticTools.Summation.DyadicBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! # Dyadic decompositions with an arbitrary lower cutoff -/

open Finset
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A half-open tail splits into its intersections with the ordinary dyadic
blocks, even when either outer endpoint cuts through a block. -/
theorem sum_Ioc_eq_dyadic_tails {E : Type*} [AddCommMonoid E] (f : ℕ → E)
    {A X k : ℕ} (hA : 1 ≤ A) (hX : X ≤ 2^k) :
    ∑ n ∈ Ioc A X, f n =
      ∑ j ∈ range k, ∑ n ∈ Ioc (max A (2^j)) (min X (2^(j+1))), f n := by
  by_cases hp : 1 ≤ X
  · have hs := sum_Icc_eq_dyadic_blocks (fun n => if A < n then f n else 0) hp hX
    have htop : (Icc 1 X).filter (fun n => A < n) = Ioc A X := by
      ext n; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
    have hblock (j : ℕ) : (dyadicBlock X j).filter (fun n => A < n) =
        Ioc (max A (2^j)) (min X (2^(j+1))) := by
      ext n; simp only [dyadicBlock,mem_filter,mem_Ioc,max_lt_iff]; tauto
    simpa only [← sum_filter, htop, hblock, ite_eq_right (not_lt_of_ge hA), zero_add] using hs
  · have hz : X = 0 := by omega
    simp [hz]

/-- The square of the norm of a tail is bounded by the number of dyadic
blocks times the sum of the squared block norms. -/
theorem norm_sum_Ioc_sq_le_dyadic_tails (f : ℕ → ℂ) {A X k : ℕ} (hA : 1 ≤ A) (hX : X ≤ 2^k) :
    ‖∑ n ∈ Ioc A X, f n‖^2 ≤
      (k : ℝ)*∑ j ∈ range k, ‖∑ n ∈ Ioc (max A (2^j)) (min X (2^(j+1))), f n‖^2 := by
  rw [sum_Ioc_eq_dyadic_tails f hA hX]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s := range k)
    (f := fun j => ‖∑ n ∈ Ioc (max A (2^j)) (min X (2^(j+1))), f n‖)

end AnalyticNumberTheory.AnalyticTools.Summation
