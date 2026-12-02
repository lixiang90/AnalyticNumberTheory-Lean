import AnalyticNumberTheory.DirichletLFunctions.TriangularCharacterSums
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Triangular sums for the odd character modulo four

The mean of the inclusive staircase is one half. At every endpoint
4k the triangular sum is exactly 2k, and hence its absolute value is
unbounded even though the modulus is fixed.
-/

noncomputable section

open Finset Filter
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

local notation "η" => ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem chiFour_ne_one : η ≠ (1 : DirichletCharacter ℂ 4) := by
  intro h
  have he := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) at he
  have hu : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
  rw [MulChar.one_apply hu, show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at he
  norm_num at he

/-- The odd quadratic character modulo four has mean cumulative sum one half. -/
theorem characterPrefixMean_chiFour : characterPrefixMean η = 1/2 := by
  rw [characterPrefixMean_eq_neg_first_moment chiFour_ne_one, characterResidueMoment_eq_range]
  have hv (n : ℕ) : η (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl
  simp_rw [hv, ZMod.χ₄_nat_eq_if_mod_four]
  norm_num [sum_range_succ]

/-- At the endpoint 4k the uncentered triangular sum of the odd character modulo four is 2k. -/
theorem triangularCharacterSum_chiFour_four_mul (k : ℕ) :
    triangularCharacterSum η (4*k) = 2*(k : ℂ) := by
  rw [Nat.mul_comm, triangularCharacterSum_mul_level chiFour_ne_one, characterPrefixMean_chiFour]
  push_cast
  ring

/-- Even at fixed modulus four, the magnitudes of the uncentered triangular sums grow without bound. -/
theorem tendsto_norm_triangularCharacterSum_chiFour :
    Tendsto (fun k : ℕ => ‖triangularCharacterSum η (4*k)‖) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  simpa only [triangularCharacterSum_chiFour_four_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] using h

end AnalyticNumberTheory.DirichletLFunctions
