import AnalyticNumberTheory.AnalyticTools.Summation.Abel

/-! # Quadratic smoothing of the harmonic sum -/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The harmonic sum with the quadratic Riesz weight at a real cutoff. -/
def quadraticHarmonicSum (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (1 - (n : ℝ)/x)^2/(n : ℝ)

/-- The first moment of the integer indices in a harmonic cutoff. -/
theorem sum_initial_natCast_real (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ)) = (N : ℝ)*((N : ℝ)+1)/2 := by
  have H := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (N+1))
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel] at H
  rw [Nat.range_succ_eq_Icc_zero, ← sum_Ioc_add_eq_sum_Icc (Nat.zero_le N)] at H
  simp only [Nat.cast_zero, add_zero, ← Icc_add_one_left_eq_Ioc, zero_add] at H
  linarith

/-- An exact expression at both integral and nonintegral endpoints. -/
theorem quadraticHarmonicSum_eq (x : ℝ) :
    quadraticHarmonicSum x = (harmonic ⌊x⌋₊ : ℝ) - 2*(⌊x⌋₊ : ℝ)/x +
      (⌊x⌋₊ : ℝ)*((⌊x⌋₊ : ℝ)+1)/(2*x^2) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 ⌊x⌋₊) :
      (1 - (n : ℝ)/x)^2/(n : ℝ) = (n : ℝ)⁻¹ - 2/x + (n : ℝ)/x^2 := by
    have hnp := (Nat.cast_pos.mpr (mem_Icc.mp hn).1 : (0 : ℝ) < n)
    by_cases hx : x = 0
    · simp [hx, one_div]
    · field_simp
      ring
  rw [quadraticHarmonicSum, sum_congr rfl he, sum_add_distrib, sum_sub_distrib, sum_const,
    Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul, ← sum_div, sum_initial_natCast_real]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  ring

/-- Smoothing subtracts 3/2 from the usual harmonic constant term. -/
theorem tendsto_quadraticHarmonicSum_sub_log :
    Tendsto (fun x : ℝ => quadraticHarmonicSum x - log x) atTop
      (𝓝 (eulerMascheroniConstant - 3/2)) := by
  have hH : Tendsto (fun x : ℝ => (harmonic ⌊x⌋₊ : ℝ) - log x) atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [sum_inv_eq_harmonic] using tendsto_sum_inv_sub_log
  have hU := tendsto_nat_floor_div_atTop (R := ℝ)
  have hI := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have H := (hH.sub (hU.const_mul 2)).add (((hU.pow 2).add (hU.mul hI)).div_const 2)
  norm_num at H
  rw [show eulerMascheroniConstant - 2 + 1/2 = eulerMascheroniConstant - 3/2 by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [quadraticHarmonicSum_eq]
  field_simp
  ring

/-- The removal due to the quadratic weight never exceeds two harmonic units. -/
theorem abs_quadraticHarmonicSum_sub_harmonic {x : ℝ} (hx : 0 < x) :
    |quadraticHarmonicSum x - (harmonic ⌊x⌋₊ : ℝ)| ≤ 2 := by
  have hN := Nat.floor_le hx.le
  have hu : quadraticHarmonicSum x ≤ (harmonic ⌊x⌋₊ : ℝ) := by
    rw [← sum_inv_eq_harmonic]
    apply sum_le_sum
    intro n hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have hr := (div_le_one hx).2 ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hN)
    have h₁ := sub_nonneg.mpr hr
    have h₂ : 1 - (n : ℝ)/x ≤ 1 := by linarith only [div_nonneg hn₀.le hx.le]
    have he : (1 - (n : ℝ)/x)^2 ≤ 1 := by nlinarith only [sq_le_sq₀ h₁ (by norm_num : (0 : ℝ) ≤ 1) |>.2 h₂]
    simpa only [one_div] using (div_le_div_of_nonneg_right he hn₀.le)
  have hratio : 2*(⌊x⌋₊ : ℝ)/x ≤ 2 := (div_le_iff₀ hx).2 (by linarith)
  have hpos : 0 ≤ (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ)+1)/(2*x^2) := by positivity
  rw [abs_le]
  exact ⟨by rw [quadraticHarmonicSum_eq]; linarith, by linarith⟩

/-- Quadratic smoothing removes exactly 3/2 units in the limit. -/
theorem tendsto_quadraticHarmonicSum_sub_harmonic :
    Tendsto (fun x : ℝ => quadraticHarmonicSum x - (harmonic ⌊x⌋₊ : ℝ)) atTop (𝓝 (-3/2)) := by
  have h := tendsto_quadraticHarmonicSum_sub_log.sub
    (show Tendsto (fun x : ℝ => (harmonic ⌊x⌋₊ : ℝ)-log x) atTop (𝓝 eulerMascheroniConstant) by
      simpa only [sum_inv_eq_harmonic] using tendsto_sum_inv_sub_log)
  simpa only [sub_sub_sub_cancel_right, sub_sub_cancel_left, neg_div] using h

end AnalyticNumberTheory.AnalyticTools.Summation
