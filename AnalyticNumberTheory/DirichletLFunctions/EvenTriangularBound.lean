import AnalyticNumberTheory.AnalyticTools.Summation.TriangularDifferences
import AnalyticNumberTheory.ExponentialSums.FiniteDifferenceSpectrum
import AnalyticNumberTheory.DirichletLFunctions.CharacterPrefixSpectrum
import AnalyticNumberTheory.DirichletLFunctions.TriangularCharacterSums
import Mathlib.Data.Nat.Periodic

/-! # The square-root bound for even triangular character sums

Evenness realizes the triangular sum as half an ordered difference sum.
Within one period the residues are distinct, and all primitive Gauss sums
have magnitude at most the square root of the modulus. Periodicity then
gives the minimum of the endpoint and the modulus.
-/

noncomputable section

open Finset AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- On the first period, the even primitive triangular sum has magnitude at most N√q/2. -/
theorem norm_triangularCharacterSum_le_of_le_level (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    {N : ℕ} (hN : N ≤ q) : ‖triangularCharacterSum χ N‖ ≤ Real.sqrt q*(N : ℝ)/2 := by
  have hd (k : ZMod q) : ‖ZMod.dft (fun a => χ a) k‖ ≤ Real.sqrt q := by
    rw [dft_character_eq_gaussSum, norm_gaussSum_of_isPrimitive hχ]
    split <;> first | exact le_rfl | exact Real.sqrt_nonneg _
  have hi : Set.InjOn (fun n : ℕ => (n : ZMod q)) (range N) := by
    intro a ha b hb hab
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hN),
      ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hN)] using congrArg ZMod.val hab
  have h := norm_sum_differences_le_of_dft (fun a => χ a) hd (range N) _ hi
  have hz : χ 0 = 0 := χ.map_zero' (by have := three_le_level_of_ne_one hne; omega)
  rw [sum_interval_differences_even (fun a => χ a) (fun a => he.eval_neg χ a) hz,
    norm_mul, Complex.norm_ofNat, card_range] at h
  change 2*‖triangularCharacterSum χ N‖ ≤ Real.sqrt q*(N : ℝ) at h
  linarith

/-- For all natural endpoints an even primitive nonprincipal character satisfies |Wχ(N)| ≤ √q min(q,N)/2. -/
theorem norm_triangularCharacterSum_le_sqrt_mul_min (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (N : ℕ) :
    ‖triangularCharacterSum χ N‖ ≤ Real.sqrt q*min (q : ℝ) (N : ℝ)/2 := by
  rw [← (triangularCharacterSum_periodic_of_even hne he).map_mod_nat N]
  apply (norm_triangularCharacterSum_le_of_le_level hχ hne he (Nat.mod_lt N (NeZero.pos q)).le).trans
  gcongr
  exact le_min (by exact_mod_cast (Nat.mod_lt N (NeZero.pos q)).le) (by exact_mod_cast Nat.mod_le N q)

end AnalyticNumberTheory.DirichletLFunctions
