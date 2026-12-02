import AnalyticNumberTheory.AnalyticTools.Summation.Multiples
import AnalyticNumberTheory.DirichletLFunctions.InducedMobius
import AnalyticNumberTheory.DirichletLFunctions.TriangularInterpolation
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Inducing triangular sums from the conductor

Möbius exclusion and the substitution n=km express a triangular sum at
level q in terms of the primitive character at real endpoints x/k. The
linear weight contributes one extra factor k under this substitution.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools.Summation
open scoped ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The real triangular sum of an induced character is an explicit divisor combination of primitive triangular sums. -/
theorem triangularCharacterSumReal_eq_primitive_divisors (χ : DirichletCharacter ℂ q) (x : ℝ) :
    triangularCharacterSumReal χ x = ∑ k ∈ (q/χ.conductor).divisors,
      (μ k : ℂ) * χ.primitiveCharacter k * (k : ℂ) * triangularCharacterSumReal χ.primitiveCharacter (x/k) := by
  let w (n : ℕ) := (x : ℂ)-(n : ℂ)
  have ht (n : ℕ) : w n * χ n = ∑ k ∈ (q/χ.conductor).divisors,
      (μ k : ℂ) * (if k ∣ n then w n * χ.primitiveCharacter n else 0) := by
    rw [character_eq_primitive_mul_moebius χ n]
    simp only [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split <;> ring
  change (∑ n ∈ Icc 1 ⌊x⌋₊, w n * χ n) = _
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.pos_of_mem_divisors hk
  rw [← mul_sum, sum_Icc_on_multiples _ _ hk', triangularCharacterSumReal, Nat.floor_div_natCast]
  simp only [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  dsimp only [w]
  simp only [Nat.cast_mul, map_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp [(show (k : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk'.ne')]

end AnalyticNumberTheory.DirichletLFunctions
