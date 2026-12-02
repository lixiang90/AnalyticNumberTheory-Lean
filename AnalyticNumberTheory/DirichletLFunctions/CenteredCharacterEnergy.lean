import AnalyticNumberTheory.AnalyticTools.ResidueSawtooth
import AnalyticNumberTheory.DirichletLFunctions.CharacterConvolutionEnergy
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMidpoint

/-! # Mean-square upper bound for centered incomplete character sums

At the q grid points a centered character prefix is minus a cyclic
convolution of the character with the bounded sawtooth array. This gives
a mean-square estimate independent of logarithmic loss and of parity.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The complete residue array of centered inclusive character sums is a convolution with the sampled sawtooth. -/
theorem centeredCharacterPrefix_eq_neg_convolution (hne : χ ≠ 1) (a : ZMod q) :
    cyclicPrefix (fun b => χ b) (a+1)-characterPrefixMean χ =
      -cyclicConvolution (fun b => χ b) residueSawtooth a := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc := characterSummatoryStep_on_cell χ (n := a.val) a.val_lt (y := (a.val : ℝ)/q)
    ⟨le_rfl, (div_lt_div_iff_of_pos_right hq).mpr (by linarith)⟩
  rw [characterSum_Icc_eq_cyclicPrefix_next hne a] at hc
  rw [← hc, characterSummatoryStep_eq_sawtooth hne, cyclicConvolution]
  simp_rw [sawtooth_sub_grid_eq_residueSawtooth]
  ring

/-- The squared centered incomplete sums over one period sum to at most q²/4 for any primitive nonprincipal character. -/
theorem sum_sq_norm_centeredCharacterPrefix_le (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (∑ a : ZMod q, ‖cyclicPrefix (fun b => χ b) (a+1)-characterPrefixMean χ‖^2) ≤ (q : ℝ)^2/4 := by
  simp_rw [centeredCharacterPrefix_eq_neg_convolution hne, norm_neg]
  apply (sum_sq_norm_characterConvolution_le hχ residueSawtooth).trans
  calc
    _ ≤ (q : ℝ)*∑ _a : ZMod q, (1/2 : ℝ)^2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
      gcongr
      exact norm_residueSawtooth_le_half a
    _ = _ := by simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

end AnalyticNumberTheory.DirichletLFunctions
