import AnalyticNumberTheory.AnalyticTools.CyclicPrefixFourier
import AnalyticNumberTheory.AnalyticTools.ResidueSummation

/-! # Averages of cumulative sums and first moments

Summing all initial segments counts each summand with an affine weight.
For a period of total sum zero the constant part cancels, leaving the
negative first moment of the residues.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {R : Type*} [CommRing R]

/-- The sum of all prefixes plus the first moment equals (N−1) times the total sum. -/
theorem sum_prefix_add_first_moment (f : ℕ → R) (N : ℕ) :
    (∑ a ∈ range N, ∑ n ∈ range a, f n) + (∑ n ∈ range N, (n : R)*f n) =
      ((N : R)-1) * ∑ n ∈ range N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ, Nat.cast_succ]
    linear_combination ih

/-- For a period of sum zero, its cumulative sums add to the negative residue first moment. -/
theorem sum_cyclicPrefix_eq_neg_first_moment {q : ℕ} [NeZero q] (f : ZMod q → R)
    (hf : ∑ n ∈ range q, f n = 0) :
    (∑ a : ZMod q, cyclicPrefix f a) = -∑ a : ZMod q, (a.val : R)*f a := by
  have h := sum_prefix_add_first_moment (fun n => f (n : ZMod q)) q
  rw [hf, mul_zero] at h
  rw [sum_residues_eq_range, sum_residues_eq_range]
  have hp : (∑ a ∈ range q, cyclicPrefix f (a : ZMod q)) = ∑ a ∈ range q, ∑ n ∈ range a, f n := by
    apply sum_congr rfl
    intro a ha
    rw [cyclicPrefix, ZMod.val_natCast_of_lt (mem_range.mp ha)]
  have hm : (∑ a ∈ range q, (((a : ZMod q).val : ℕ) : R)*f (a : ZMod q)) =
      ∑ a ∈ range q, (a : R)*f (a : ZMod q) := by
    apply sum_congr rfl
    intro a ha
    rw [ZMod.val_natCast_of_lt (mem_range.mp ha)]
  rw [hp, hm]
  exact eq_neg_of_add_eq_zero_left h

end AnalyticNumberTheory.AnalyticTools.Summation
