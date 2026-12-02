import AnalyticNumberTheory.DirichletLFunctions.CharacterVerticalOrder

/-! # Lower bounds on admissible height exponents for primitive L-functions -/

noncomputable section

open Set Filter Complex
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The line of slope −1 that gives the exact order to the left of the imaginary axis
is a supporting line for the whole vertical order function. -/
theorem primitiveLFunction_verticalOrder_lower (hp : χ.IsPrimitive) (hq : 2 ≤ q) (σ : ℝ) :
    max 0 (1/2-σ) ≤ verticalOrder χ.LFunction σ := by
  refine max_le (verticalOrder_nonneg ..) ?_
  by_cases hσ : σ ≤ 0
  · exact (primitiveLFunction_verticalOrder_of_nonpos hp hq hσ).ge
  have hpos := lt_of_not_ge hσ
  have H := (convexOn_primitiveLFunction_verticalOrder hp hq).slope_mono_adjacent
    (mem_univ (-1:ℝ)) (mem_univ σ) (by norm_num : (-1:ℝ)<0) hpos
  rw [primitiveLFunction_verticalOrder_of_nonpos hp hq (le_refl 0),
    primitiveLFunction_verticalOrder_of_nonpos hp hq (show (-1:ℝ)≤0 by norm_num)] at H
  norm_num at H
  linarith [(le_div_iff₀ hpos).mp H]

/-- When 0 < σ < 1/4, the height exponent σ cannot bound a fixed primitive L-function,
even with a constant allowed to depend on the modulus and character. -/
theorem primitiveLFunction_not_height_pow_of_lt_quarter (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) (1/4)) :
    ¬HasVerticalOrder χ.LFunction σ σ := by
  intro H
  have hlow := (le_max_right 0 (1/2-σ)).trans (primitiveLFunction_verticalOrder_lower hp hq σ)
  have hhi := verticalOrder_le_of_hasVerticalOrder hσ.1.le H
  linarith [hσ.2]

/-- In particular, absorbing q-factors into the constant still cannot yield the proposed
power (|t|+2)^σ on the first quarter of the critical strip. -/
theorem primitiveLFunction_no_uniform_height_pow_of_lt_quarter (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) (1/4)) :
    ¬∃ C : ℝ, ∀ t : ℝ, ‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I)‖ ≤ C*(|t|+2)^σ := by
  rintro ⟨C,hC⟩
  apply primitiveLFunction_not_height_pow_of_lt_quarter hp hq hσ
  apply Asymptotics.isBigO_iff.mpr
  exact ⟨C,Eventually.of_forall fun t => by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0≤|t|+2) σ)] using hC t⟩

end AnalyticNumberTheory.DirichletLFunctions
