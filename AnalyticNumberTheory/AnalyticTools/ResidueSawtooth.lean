import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin
import Mathlib.Data.ZMod.Basic

/-! # Sampling the sawtooth on a residue mesh

At an integer divided by q the fractional part is its least residue
divided by q. A difference of two sampled arguments consequently depends
only on the difference of their residue classes.
-/

noncomputable section

open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- The complex-valued sawtooth kernel on the residues modulo q. -/
def residueSawtooth (a : ZMod q) : ℂ := (a.val : ℂ)/q-1/2

/-- At every integral numerator the sawtooth is the value of its sampled kernel at the residue class. -/
theorem sawtooth_int_div_eq_residueSawtooth (k : ℤ) :
    (sawtooth ((k : ℝ)/q) : ℂ) = residueSawtooth (k : ZMod q) := by
  rw [sawtooth, Int.fract_div_intCast_eq_div_intCast_mod, ← ZMod.val_intCast (n := q) k, residueSawtooth]
  push_cast
  rfl

/-- At a mesh point, translating by another mesh point is subtraction in the residue ring. -/
theorem sawtooth_sub_grid_eq_residueSawtooth (a b : ZMod q) :
    (sawtooth ((a.val : ℝ)/q-(b.val : ℝ)/q) : ℂ) = residueSawtooth (a-b) := by
  have ht := sawtooth_int_div_eq_residueSawtooth (q := q) ((a.val : ℤ)-(b.val : ℤ))
  simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_div] using ht

/-- The sampled sawtooth has norm at most one half on the entire residue ring. -/
theorem norm_residueSawtooth_le_half (a : ZMod q) : ‖residueSawtooth a‖ ≤ 1/2 := by
  have ht := sawtooth_int_div_eq_residueSawtooth (q := q) (a.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at ht
  rw [← ht, Complex.norm_real, Real.norm_eq_abs]
  exact sawtooth_abs_le _

end AnalyticNumberTheory.AnalyticTools
