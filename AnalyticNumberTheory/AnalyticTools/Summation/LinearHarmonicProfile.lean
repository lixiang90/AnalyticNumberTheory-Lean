import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicProfile

/-! # Linear harmonic smoothing at a moving real endpoint -/

noncomputable section
open Real Finset Filter Set
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The harmonic sum with the linear Riesz weight. -/
def linearHarmonicSum (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (1-(n : ℝ)/y)/(n : ℝ)

/-- Linear smoothing subtracts the relative position of the last index. -/
theorem linearHarmonicSum_eq (y : ℝ) :
    linearHarmonicSum y = (harmonic ⌊y⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)/y := by
  have he (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊y⌋₊) :
      (1-(n : ℝ)/y)/(n : ℝ) = (n : ℝ)⁻¹-1/y := by
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    field_simp
  rw [linearHarmonicSum, sum_congr rfl he, sum_sub_distrib, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel_right, nsmul_eq_mul, ← sum_inv_eq_harmonic]
  ring

/-- The error after the logarithm and constant, multiplied by the cutoff. -/
def linearHarmonicProfile (y : ℝ) : ℝ := y*(linearHarmonicSum y - log y - (eulerMascheroniConstant-1))

/-- The linear profile is half the derivative of y times the quadratic profile. -/
theorem linearHarmonicProfile_eq_quadratic {y : ℝ} (hy : 0 < y) :
    linearHarmonicProfile y = (quadraticHarmonicProfile y + y * deriv quadraticHarmonicProfile y)/2 := by
  rw [(hasDerivAt_quadraticHarmonicProfile hy).deriv]
  simp only [linearHarmonicProfile, quadraticHarmonicProfile, quadraticHarmonicRemainder,
    linearHarmonicSum_eq, quadraticHarmonicSum_eq]
  field_simp
  ring

/-- The linear profile approaches one half with an explicit 2/y error, including integral endpoints. -/
theorem abs_linearHarmonicProfile_sub_half {y : ℝ} (hy : 0 < y) :
    |linearHarmonicProfile y - 1/2| ≤ 2/y := by
  have hform : quadraticHarmonicProfile y-1 = y*quadraticHarmonicRemainder y := by
    dsimp only [quadraticHarmonicProfile, quadraticHarmonicRemainder]
    field_simp
  have hq : |quadraticHarmonicProfile y-1| ≤ 1/(2*y) := by
    rw [hform, abs_mul, abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_left (abs_quadraticHarmonicRemainder_le hy) hy.le).trans_eq (by field_simp)
  have hd : |y*deriv quadraticHarmonicProfile y| ≤ 2/y := by
    rw [abs_mul, abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_left (abs_deriv_quadraticHarmonicProfile_le hy) hy.le).trans_eq (by field_simp)
  rw [linearHarmonicProfile_eq_quadratic hy,
    show (quadraticHarmonicProfile y + y*deriv quadraticHarmonicProfile y)/2-1/2 =
      ((quadraticHarmonicProfile y-1) + y*deriv quadraticHarmonicProfile y)/2 by ring,
    abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hh := (abs_add_le _ _).trans (add_le_add hq hd)
  exact (div_le_div_of_nonneg_right hh (by norm_num)).trans (by field_simp; linarith)

/-- On the first unit interval the profile has the elementary form y(1−γ−log y). -/
theorem linearHarmonicProfile_of_lt_one {y : ℝ} (hy : y < 1) :
    linearHarmonicProfile y = y*(1-eulerMascheroniConstant-log y) := by
  simp only [linearHarmonicProfile, linearHarmonicSum_eq, Nat.floor_eq_zero.mpr hy,
    harmonic_zero, Rat.cast_zero, Nat.cast_zero, zero_div, sub_zero]
  ring

/-- The right derivative uses the harmonic sum through the endpoint even when
the real cutoff is an integer. -/
theorem hasDerivWithinAt_linearHarmonicProfile_right {y : ℝ} (hy : 0 < y) :
    HasDerivWithinAt linearHarmonicProfile ((harmonic ⌊y⌋₊ : ℝ) - log y - eulerMascheroniConstant)
      (Ici y) y := by
  let H : ℝ := harmonic ⌊y⌋₊
  let N : ℝ := ⌊y⌋₊
  have hh : linearHarmonicProfile =ᶠ[𝓝[≥] y] fun t : ℝ => t*(H-log t-(eulerMascheroniConstant-1))-N := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Nat.lt_floor_add_one y))] with t ht ht'
    have hyt : y ≤ t := ht
    have hp := hy.trans_le hyt
    have he : ⌊t⌋₊ = ⌊y⌋₊ := le_antisymm (by
      have hlt := (Nat.floor_lt hp.le).2 (show t < ((⌊y⌋₊+1 : ℕ) : ℝ) by simpa using ht')
      omega) (Nat.floor_mono hyt)
    rw [linearHarmonicProfile, linearHarmonicSum_eq, he]
    dsimp only [N, H]
    field_simp
    ring
  have h := ((hasDerivAt_id y).mul (((Real.hasDerivAt_log hy.ne').const_sub H).sub_const
    (eulerMascheroniConstant-1))).sub_const N
  apply (h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hh self_mem_Ici).congr_deriv
  dsimp only [id, H]
  field_simp
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
