import AnalyticNumberTheory.DivisorProblems.SharpSawtoothFourier

/-! # Sine series of the centered fractional part at all points

At each integral jump the symmetric value is zero. Away from the jumps,
the quantitative sawtooth approximation tends to zero with the reciprocal
of the cutoff times the distance to the nearest integer.
-/

noncomputable section

open Filter Finset AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.DivisorProblems
open scoped Topology Classical

namespace AnalyticNumberTheory.ExponentialSums

/-- Centered fractional part, assigned the arithmetic midpoint zero at every integral jump. -/
def midpointSawtooth (x : ℝ) : ℝ :=
  if ∃ m : ℤ, x = m then 0 else sawtooth x

/-- The midpoint assigned to an integral jump is zero. -/
@[simp]
theorem midpointSawtooth_intCast (m : ℤ) : midpointSawtooth m = 0 := by
  unfold midpointSawtooth
  exact ite_eq_left ⟨m, rfl⟩

/-- Taking midpoint values at jumps preserves period one. -/
theorem midpointSawtooth_periodic : Function.Periodic midpointSawtooth 1 := by
  intro x
  have hint : (∃ m : ℤ, x+1 = m) ↔ ∃ m : ℤ, x = m := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m-1, by push_cast; linarith⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m+1, by push_cast; rfl⟩
  simp only [midpointSawtooth, hint, sawtooth_periodic x]

/-- Every finite harmonic sine sum vanishes at an integer argument. -/
theorem sawtoothSineSum_intCast (H : ℕ) (m : ℤ) : sawtoothSineSum H m = 0 := by
  unfold sawtoothSineSum
  apply sum_eq_zero
  intro n _
  have ha : 2*Real.pi*(n : ℝ)*(m : ℝ) = (((2 : ℤ)*n*m : ℤ) : ℝ)*Real.pi := by push_cast; ring
  rw [ha, Real.sin_int_mul_pi, zero_div]

/-- The midpoint convention preserves the distance-sensitive error bound, also at the jumps. -/
theorem abs_midpointSawtooth_add_sineSum_le (H : ℕ) (x : ℝ) :
    |midpointSawtooth x + sawtoothSineSum H x| ≤ 6/(1+(H : ℝ)*distToInt x) := by
  by_cases hx : ∃ m : ℤ, x = m
  · obtain ⟨m, rfl⟩ := hx
    rw [midpointSawtooth_intCast, sawtoothSineSum_intCast, zero_add, abs_zero]
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg H) (distToInt_nonneg _)))
  · simpa only [midpointSawtooth, ite_eq_right hx] using abs_sawtooth_add_sineSum_le H x

/-- At every real argument, the ordered sine partial sums converge to the negative midpoint sawtooth. -/
theorem tendsto_sawtoothSineSum (x : ℝ) :
    Tendsto (fun H : ℕ => sawtoothSineSum H x) atTop (𝓝 (-midpointSawtooth x)) := by
  by_cases hx : ∃ m : ℤ, x = m
  · obtain ⟨m, rfl⟩ := hx
    simp only [midpointSawtooth_intCast, neg_zero, sawtoothSineSum_intCast]
    exact tendsto_const_nhds
  · have hd : 0 < distToInt x := (distToInt_pos_iff x).mpr (by simpa only [not_exists] using hx)
    have ht : Tendsto (fun H : ℕ => 1+(H : ℝ)*distToInt x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
    have herror : Tendsto (fun H : ℕ => (6 : ℝ)/(1+(H : ℝ)*distToInt x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ herror
    intro H
    simpa only [Real.norm_eq_abs, sub_neg_eq_add, add_comm (sawtoothSineSum H x)] using
      abs_midpointSawtooth_add_sineSum_le H x

end AnalyticNumberTheory.ExponentialSums
