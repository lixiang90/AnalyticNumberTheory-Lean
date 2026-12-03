import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The logarithmic abscissa for finite-height Perron inversion -/

noncomputable section

namespace AnalyticNumberTheory.DirichletSeries

/-- The usual right line for a sharp cutoff x, with x^c proportional to x. -/
def perronCutoffAbscissa (x : ℝ) : ℝ := 1 + 1 / Real.log x

/-- For cutoffs at least two the canonical right line lies between one and three. -/
theorem perronCutoffAbscissa_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 < perronCutoffAbscissa x ∧ perronCutoffAbscissa x ≤ 3 := by
  have hlog : (1/2 : ℝ) < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log zero_lt_two hx)
  have hpos : 0 < Real.log x := by linarith
  have hinv : 1 / Real.log x ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  constructor <;> dsimp [perronCutoffAbscissa] <;> linarith [one_div_pos.mpr hpos]

/-- Moving to the logarithmic abscissa multiplies x by exactly e. -/
theorem rpow_perronCutoffAbscissa {x : ℝ} (hx : 1 < x) :
    x ^ perronCutoffAbscissa x = x * Real.exp 1 := by
  have hx₀ := zero_lt_one.trans hx
  rw [perronCutoffAbscissa, Real.rpow_add hx₀, Real.rpow_one,
    Real.rpow_def_of_pos hx₀, mul_one_div_cancel (Real.log_pos hx).ne']

/-- The reciprocal distance of the right line from the pole is log x. -/
theorem inv_perronCutoffAbscissa_sub_one (x : ℝ) :
    (perronCutoffAbscissa x - 1)⁻¹ = Real.log x := by
  simp [perronCutoffAbscissa, one_div]

end AnalyticNumberTheory.DirichletSeries
