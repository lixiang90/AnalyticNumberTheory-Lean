import AnalyticNumberTheory.AnalyticTools.Summation.LinearPrefixWeights
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepParity

/-! # Linear drift of the triangularly weighted character sum

Summing the inclusive character prefixes gives the triangular weight.
Over one full period it increases by q times the mean of the character
staircase. Subtracting this linear term gives a periodic sequence, and
for a nonprincipal even character the triangular sum itself is periodic.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The sharp triangular sum over positive integers with weight N−n. -/
def triangularCharacterSum (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, ((N : ℂ)-(n : ℂ))*χ n

/-- The inclusive character sum through any endpoint is the cyclic prefix one step past its residue. -/
theorem characterSum_Icc_eq_cyclicPrefix_nat (hne : χ ≠ 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ n) = cyclicPrefix (fun a => χ a) ((N : ZMod q)+1) := by
  have hz : (∑ n ∈ range q, χ n) = 0 := by simp [sum_range_eq, hne]
  have he : (range (N+1)).erase 0 = Icc 1 N := by
    ext n
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [← he, sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos _)), Nat.cast_zero,
    χ.map_zero' (by have := three_le_level_of_ne_one hne; omega), sub_zero,
    sum_range_eq_cyclicPrefix _ hz, Nat.cast_succ]

/-- The triangular sum is the sum of the inclusive cyclic character prefixes before N. -/
theorem triangularCharacterSum_eq_sum_cyclicPrefix (hne : χ ≠ 1) (N : ℕ) :
    triangularCharacterSum χ N = ∑ k ∈ range N, cyclicPrefix (fun a => χ a) ((k : ZMod q)+1) := by
  rw [triangularCharacterSum, sum_linearWeight_eq_sum_prefix]
  exact sum_congr rfl fun k _ => characterSum_Icc_eq_cyclicPrefix_nat hne k

/-- Extending the endpoint by q adds q times the integral mean of the incomplete character sum. -/
theorem triangularCharacterSum_add_level (hne : χ ≠ 1) (N : ℕ) :
    triangularCharacterSum χ (N+q) = triangularCharacterSum χ N + (q : ℂ)*characterPrefixMean χ := by
  rw [triangularCharacterSum_eq_sum_cyclicPrefix hne, triangularCharacterSum_eq_sum_cyclicPrefix hne,
    sum_range_add_modulus (fun a => cyclicPrefix (fun t => χ t) (a+1)), characterPrefixMean_eq_grid]
  simp_rw [characterSum_Icc_eq_cyclicPrefix_next hne]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)), one_mul]

/-- Removing the linear term N A(χ) leaves a q-periodic sequence. -/
theorem triangularCharacterSum_sub_mean_periodic (hne : χ ≠ 1) :
    Function.Periodic (fun N : ℕ => triangularCharacterSum χ N-(N : ℂ)*characterPrefixMean χ) q := by
  intro N
  change triangularCharacterSum χ (N+q)-((N+q : ℕ) : ℂ)*characterPrefixMean χ = _
  rw [triangularCharacterSum_add_level hne, Nat.cast_add]
  ring

/-- For an even nonprincipal character the triangularly weighted sum is itself periodic. -/
theorem triangularCharacterSum_periodic_of_even (hne : χ ≠ 1) (he : χ.Even) :
    Function.Periodic (triangularCharacterSum χ) q := by
  intro N
  simp only [triangularCharacterSum_add_level hne, characterPrefixMean_eq_zero_of_even hne he, mul_zero, add_zero]

/-- At every multiple of the modulus the triangular sum equals its linear term exactly. -/
theorem triangularCharacterSum_mul_level (hne : χ ≠ 1) (k : ℕ) :
    triangularCharacterSum χ (k*q) = (k : ℂ)*(q : ℂ)*characterPrefixMean χ := by
  induction k with
  | zero => simp [triangularCharacterSum]
  | succ k ih => rw [Nat.succ_mul, triangularCharacterSum_add_level hne, ih, Nat.cast_succ]; ring

end AnalyticNumberTheory.DirichletLFunctions
