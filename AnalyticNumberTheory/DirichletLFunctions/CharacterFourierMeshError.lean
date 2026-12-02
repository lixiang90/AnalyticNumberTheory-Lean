import AnalyticNumberTheory.AnalyticTools.CyclicPrefixMeshError
import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierInversion

/-! # Fourier truncation of character sums at integral endpoints

At an integral endpoint half the last term must be retained. The
remainder of the paired Gauss polynomial is bounded uniformly over
all integral endpoints by 12 q H_{q−1}/H.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- At any integral endpoint k the symmetric value subtracts exactly χ(k)/2 from the inclusive sum. -/
theorem characterSummatoryMidpoint_on_grid (hne : χ ≠ 1) (k : ℤ) :
    characterSummatoryMidpoint χ ((k : ℝ)/q) = characterSummatoryStep χ ((k : ℝ)/q) - χ (k : ZMod q)/2 := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hk : (q : ℝ)*((k : ℝ)/q) = k := by field_simp
  rw [characterSummatoryMidpoint_eq_step_sub_half hne, hk, Int.floor_intCast, ite_eq_left ⟨k, rfl⟩]

/-- Uniform harmonic bound for the finite Gauss expansion at all integral endpoints. -/
theorem norm_characterFourierPartialSum_sub_midpoint_on_grid_le (hne : χ ≠ 1) {H : ℕ} (hH : 0 < H) (k : ℤ) :
    ‖characterFourierPartialSum χ H ((k : ℝ)/q)-characterSummatoryMidpoint χ ((k : ℝ)/q)‖ ≤
      12*(q : ℝ)*(harmonic (q-1) : ℝ)/H := by
  rw [characterFourierPartialSum_eq_sineApprox hne, characterSummatoryMidpoint_eq_cyclicPrefix hne]
  simpa only [mul_one] using norm_cyclicPrefixSineApprox_sub_midpoint_on_grid_le (fun a => χ a)
    (sum_zmod_eq_zero_of_ne_one hne) (fun a => χ.norm_le_one a) hH k

/-- The Gauss expansion approximates the half-weighted sum to order q(1+log q)/H uniformly in the endpoint k. -/
theorem norm_characterFourierPartialSum_sub_halfWeighted_le_log (hne : χ ≠ 1) {H : ℕ} (hH : 0 < H) (k : ℤ) :
    ‖characterFourierPartialSum χ H ((k : ℝ)/q) -
      (characterSummatoryStep χ ((k : ℝ)/q) - χ (k : ZMod q)/2)‖ ≤
      12*(q : ℝ)*(1+Real.log q)/H := by
  rw [← characterSummatoryMidpoint_on_grid hne]
  apply (norm_characterFourierPartialSum_sub_midpoint_on_grid_le hne hH k).trans
  have hq := three_le_level_of_ne_one hne
  have hpos : (0 : ℝ) < ((q-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  have hlog : Real.log ((q-1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast Nat.sub_le q 1)
  gcongr
  exact (harmonic_le_one_add_log (q-1)).trans (add_le_add_right hlog 1)

end AnalyticNumberTheory.DirichletLFunctions
