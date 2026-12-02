import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Nonnegative periodic weights on intervals

Translation permutes one complete residue system. Enlarging an interval
to the next whole number of periods bounds its mass with the integer
ceiling of its length divided by the modulus.
-/

open Finset

namespace AnalyticNumberTheory.AnalyticTools.Summation

open AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- An interval consisting of k whole periods has exactly k copies of the full residue sum. -/
theorem sum_Ioc_full_periods {A : Type*} [AddCommMonoid A] (F : ZMod q → A) (M k : ℕ) :
    ∑ n ∈ Ioc M (M+k*q), F n = k • ∑ a, F a := by
  let G (a : ZMod q) := F (((M+1 : ℕ) : ZMod q)+a)
  have hp : Function.Periodic (fun n : ℕ => G n) q := fun n => by simp
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  rw [show M+k*q+1-(M+1) = k*q by omega]
  calc
    _ = ∑ n ∈ range (k*q), G n := by
      apply sum_congr rfl
      intro n _
      simp [G, add_comm, add_left_comm]
    _ = k • ∑ a, G a := by rw [sum_range_full_periods hp k, ← sum_residues_eq_range]
    _ = _ := congrArg (k • ·) (Equiv.sum_comp (Equiv.addLeft (((M+1 : ℕ) : ZMod q))) F)

/-- A nonnegative residue weight on N consecutive integers has mass at most
(1 + ⌊(N−1)/q⌋) times its mass on the residue ring. -/
theorem sum_Ioc_le_full_periods (F : ZMod q → ℝ) (hF : ∀ a, 0 ≤ F a) (M N : ℕ) :
    ∑ n ∈ Ioc M (M+N), F n ≤ ((1+(N-1)/q : ℕ) : ℝ) * ∑ a, F a := by
  let k := 1+(N-1)/q
  have hN : N ≤ k*q := by
    have hrem := Nat.mod_lt (N-1) (NeZero.pos q)
    have hdiv := Nat.mod_add_div (N-1) q
    dsimp only [k]
    rw [Nat.add_mul, one_mul, Nat.mul_comm ((N-1)/q) q]
    omega
  calc
    _ ≤ ∑ n ∈ Ioc M (M+k*q), F n := sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans (Nat.add_le_add_left hN M)⟩)
      (fun n _ _ => hF n)
    _ = _ := by rw [sum_Ioc_full_periods, nsmul_eq_mul]

end AnalyticNumberTheory.AnalyticTools.Summation
