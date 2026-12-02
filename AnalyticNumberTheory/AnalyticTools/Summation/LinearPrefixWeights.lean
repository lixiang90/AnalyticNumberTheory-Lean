import AnalyticNumberTheory.AnalyticTools.CyclicPrefixFourier
import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import Mathlib.Order.Interval.Finset.Nat

/-! # Linear weights and complete-period increments of prefix sums

A linearly weighted sum is the sum of its inclusive prefixes. For
zero-mean cyclic weights ordinary prefixes reduce to their residue
representatives, and every consecutive block of a full period has the
same total.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The sum with weight N−n equals the sum of the inclusive prefixes before the endpoint N. -/
theorem sum_linearWeight_eq_sum_prefix {R : Type*} [Ring R] (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((N : R)-(n : R))*f n) = ∑ k ∈ range N, ∑ n ∈ Icc 1 k, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos N), sub_self, zero_mul, add_zero, sum_range_succ, ← ih, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_succ]
    noncomm_ring

variable {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A]

/-- A zero-sum cyclic array has the same prefix at any natural endpoint and at its residue representative. -/
theorem sum_range_eq_cyclicPrefix (F : ZMod q → A) (hz : ∑ n ∈ range q, F n = 0) (N : ℕ) :
    (∑ n ∈ range N, F n) = cyclicPrefix F (N : ZMod q) := by
  induction N with
  | zero => simp [cyclicPrefix]
  | succ N ih => rw [sum_range_succ, ih, Nat.cast_succ, cyclicPrefix_add_one F hz]

/-- Extending any residue-weighted initial sum by q adds exactly the full residue sum. -/
theorem sum_range_add_modulus (F : ZMod q → A) (N : ℕ) :
    (∑ n ∈ range (N+q), F n) = (∑ n ∈ range N, F n) + ∑ a, F a := by
  rw [sum_range_add]
  congr 1
  simp only [Nat.cast_add]
  exact (sum_residues_eq_range (fun a => F ((N : ZMod q)+a))).symm.trans
    (Equiv.sum_comp (Equiv.addLeft (N : ZMod q)) F)

end AnalyticNumberTheory.AnalyticTools.Summation
