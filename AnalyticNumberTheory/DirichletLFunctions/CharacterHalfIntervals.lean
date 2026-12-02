import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

/-! # Character sums on a lower half-period

Multiplication by two permutes residue classes whenever two is a unit.
The change in the least nonnegative representative records exactly which
summands cross the midpoint.
-/

noncomputable section

open Finset
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {R : Type*} [CommRing R]

/-- First moment of the least nonnegative representatives with character weight. -/
def characterResidueMoment (χ : DirichletCharacter R q) : R :=
  ∑ a : ZMod q, χ a * (a.val : R)

/-- Sum of the character on representatives 0 ≤ a < q/2. -/
def characterLowerHalfSum (χ : DirichletCharacter R q) : R :=
  ∑ a : ZMod q, if 2 * a.val < q then χ a else 0

/-- The character first moment written over an initial segment of the naturals. -/
theorem characterResidueMoment_eq_range (χ : DirichletCharacter R q) :
    characterResidueMoment χ = ∑ n ∈ range q, χ (n : ZMod q) * (n : R) := by
  rw [characterResidueMoment, sum_residues_eq_range]
  exact sum_congr rfl fun n hn => by rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]

/-- The integer cutoff in the lower half-period formula works for either parity of q. -/
theorem characterLowerHalfSum_eq_range (χ : DirichletCharacter R q) :
    characterLowerHalfSum χ = ∑ n ∈ range ((q + 1) / 2), χ (n : ZMod q) := by
  rw [characterLowerHalfSum, sum_residues_eq_range]
  calc
    _ = ∑ n ∈ range q, if n < (q + 1) / 2 then χ (n : ZMod q) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]
      split_ifs <;> first | rfl | omega
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      omega

/-- Doubling relates the first moment of a mean-zero character to its lower
half-period sum. The identity is valid over arbitrary commutative rings. -/
theorem characterResidueMoment_double (χ : DirichletCharacter R q) (h2 : IsUnit (2 : ZMod q))
    (hz : ∑ a : ZMod q, χ a = 0) :
    characterResidueMoment χ =
      χ 2 * (2 * characterResidueMoment χ + (q : R) * characterLowerHalfSum χ) := by
  have he (a : ZMod q) : χ (2 * a) * (((2 * a).val : ℕ) : R) =
      χ 2 * (2 * (χ a * (a.val : R)) - (q : R) * χ a +
        (q : R) * (if 2 * a.val < q then χ a else 0)) := by
    rw [map_mul, two_mul a]
    by_cases h : 2 * a.val < q
    · rw [ite_eq_left h, ZMod.val_add_of_lt (by omega : a.val + a.val < q), Nat.cast_add]
      ring
    · have hq : q ≤ a.val + a.val := by omega
      rw [ite_eq_right h, ZMod.val_add_of_le hq, Nat.cast_sub hq, Nat.cast_add]
      ring
  have hbij : Function.Bijective ((2 : ZMod q) * ·) := by
    simpa only [h2.unit_spec] using h2.unit.mulLeft_bijective
  calc
    _ = ∑ a : ZMod q, χ (2 * a) * (((2 * a).val : ℕ) : R) :=
      (Fintype.sum_bijective _ hbij _
        (fun a : ZMod q => χ a * (a.val : R)) fun _ => rfl).symm
    _ = _ := by
      simp_rw [he]
      rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hz]
      simp [characterResidueMoment, characterLowerHalfSum]

/-- For a quadratic character at two the doubling formula can be solved without division. -/
theorem characterLowerHalfSum_mul_modulus (χ : DirichletCharacter R q) (h2 : IsUnit (2 : ZMod q))
    (hz : ∑ a : ZMod q, χ a = 0) (hs : χ 2 ^ 2 = 1) :
    (q : R) * characterLowerHalfSum χ = (χ 2 - 2) * characterResidueMoment χ := by
  have h := congrArg (fun t : R => χ 2 * t) (characterResidueMoment_double χ h2 hz)
  change χ 2 * characterResidueMoment χ = χ 2 * (χ 2 * _) at h
  rw [← mul_assoc, ← sq, hs, one_mul] at h
  linear_combination -h

end AnalyticNumberTheory.DirichletLFunctions
