import AnalyticNumberTheory.DirichletLFunctions.ZeroFreeRegion
import AnalyticNumberTheory.DirichletSeries.VerticalPowerComparison

/-! # Growth exponents of a Dirichlet L-function in and to the right of the critical strip -/

noncomputable section

open Complex Filter Set
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Throughout the closed critical strip every exponent strictly above (1−σ)/2 bounds an L-function. -/
theorem hasVerticalOrder_LFunction_critical (χ : DirichletCharacter ℂ q) {σ ε : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) :
    HasVerticalOrder χ.LFunction σ ((1-σ)/2+ε) := by
  let m := (1-σ)/2+ε
  obtain ⟨C,hC,H⟩ := norm_LFunction_convexity_bound hε
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C*(q : ℝ)^m, eventually_comap.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  intro t ht
  have h := H (χ := χ) (t := t) hσ (.inr (ht ▸ hx))
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_assoc]
  exact h

/-- The height-aspect order is at most (1−σ)/2 on the closed critical strip, for every character. -/
theorem verticalOrder_LFunction_critical_le (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : verticalOrder χ.LFunction σ ≤ (1-σ)/2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact verticalOrder_le_of_hasVerticalOrder (by linarith [hσ.2])
    (hasVerticalOrder_LFunction_critical χ hσ hε)

/-- Beyond absolute convergence, an exponent is admissible if and only if it is nonnegative. -/
theorem hasVerticalOrder_LFunction_right_iff (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hσ : 1 < σ) (ν : ℝ) : HasVerticalOrder χ.LFunction σ ν ↔ 0 ≤ ν := by
  let B := 1+1/(σ-1)
  have hB : 0 < B := by dsimp [B]; positivity
  apply hasVerticalOrder_iff_of_power_bounds (c := 1/B) (C := B) (T := 0) (by positivity)
  intro t _
  let s := (σ : ℂ)+t*I
  have hr : s.re = σ := by simp [s]
  have hpos : 0 < ‖χ.LFunction s‖ := norm_pos_iff.mpr (χ.LFunction_ne_zero_of_one_le_re
    (.inr (by intro h; have := congrArg Complex.re h; simp [hr] at this; linarith)) (hr ▸ hσ.le))
  have hu := norm_LFunction_le_one_add_inv χ (s := s) (hr ▸ hσ)
  have hl := norm_inv_LFunction_le_one_add_inv χ (s := s) (hr ▸ hσ)
  rw [norm_inv, hr] at hl
  rw [hr] at hu
  simp only [Real.rpow_zero, mul_one]
  refine ⟨(div_le_iff₀ hB).mpr ?_, hu⟩
  have hm := mul_le_mul_of_nonneg_left hl hpos.le
  rwa [mul_inv_cancel₀ hpos.ne'] at hm

/-- The height-aspect order is zero on the whole closed half-plane σ ≥ 1. -/
theorem verticalOrder_LFunction_right (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 ≤ σ) :
    verticalOrder χ.LFunction σ = 0 := by
  apply le_antisymm _ (verticalOrder_nonneg ..)
  rcases hσ.eq_or_lt with rfl | h
  · simpa using verticalOrder_LFunction_critical_le χ (right_mem_Icc.mpr zero_le_one)
  · exact verticalOrder_le_of_hasVerticalOrder le_rfl ((hasVerticalOrder_LFunction_right_iff χ h 0).mpr le_rfl)

end AnalyticNumberTheory.DirichletLFunctions
