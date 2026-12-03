import AnalyticNumberTheory.DirichletSeries.DivisorConvolutionMeans
import AnalyticNumberTheory.AnalyticTools.HarmonicRemainder

/-! # Quantitative constant terms for harmonic divisor convolutions -/

noncomputable section

open Finset Real
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletSeries

/-- The remainder in the harmonic asymptotic is bounded by a single power on
both sides of the first integer, for any exponent between zero and one. -/
theorem harmonic_remainder_le_rpow {δ y : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hy : 0 < y) :
    |(harmonic ⌊y⌋₊ : ℝ) - log y - eulerMascheroniConstant| ≤
      (1 + δ⁻¹) * y^(-δ) := by
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ' := Real.one_half_lt_eulerMascheroniConstant
  by_cases h₁ : 1 ≤ y
  · apply (harmonic_floor_remainder hy).trans
    rw [one_div, ← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [inv_pos.mpr hδ]))
  have hf : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h₁)
  have hinv : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 (le_of_not_ge h₁)
  have hp := Real.one_le_rpow hinv hδ.le
  have hl := Real.log_le_rpow_div (inv_nonneg.mpr hy.le) hδ
  rw [Real.log_inv] at hl
  rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at hl hp
  simp only [hf, harmonic_zero, Rat.cast_zero, zero_sub]
  rw [abs_le]
  constructor
  · have hlog := Real.log_nonpos hy.le (le_of_not_ge h₁)
    nlinarith only [hlog, hp, hγ, mul_nonneg (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg hy.le (-δ))]
  · rw [div_eq_mul_inv] at hl
    nlinarith only [hl, hγ', hp]

/-- After subtraction of the leading logarithm and constant, the remaining
series is exactly the convolution with the harmonic remainder at x/d. -/
theorem harmonic_convolution_remainder {g : ℕ → ℝ} (g₀ : g 0 = 0) (hg : Summable g)
    (hγ : Summable (fun d : ℕ => g d * (eulerMascheroniConstant - log d)))
    {x : ℝ} (hx : 0 < x) :
    (∑' d : ℕ, g d * (harmonic (⌊x⌋₊/d) : ℝ)) - (∑' d, g d)*log x -
        (∑' d : ℕ, g d*(eulerMascheroniConstant - log d)) =
      ∑' d : ℕ, g d*((harmonic ⌊x/(d : ℝ)⌋₊ : ℝ) - log (x/d) - eulerMascheroniConstant) := by
  have hs (d : ℕ) (hd : d ∉ Icc 1 ⌊x⌋₊) : g d * (harmonic (⌊x⌋₊/d) : ℝ) = 0 := by
    by_cases hz : d = 0
    · simp [hz, g₀]
    rw [Nat.div_eq_of_lt (by simp only [mem_Icc, not_and_or, not_le] at hd; omega : ⌊x⌋₊ < d)]
    simp
  have hfin := (hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hs).summable
  rw [← tsum_mul_right, ← hfin.tsum_sub (hg.mul_right _), ← (hfin.sub (hg.mul_right _)).tsum_sub hγ]
  apply tsum_congr
  intro d
  by_cases hd : d = 0
  · simp [hd, g₀]
  rw [Nat.floor_div_natCast, Real.log_div hx.ne' (Nat.cast_ne_zero.mpr hd)]
  ring

/-- An absolute δ-moment of the divisor coefficients gives a uniform
O(x⁻ᵟ) remainder for every positive real cutoff. -/
theorem abs_harmonic_convolution_remainder {g : ℕ → ℝ} (g₀ : g 0 = 0) (hg : Summable g)
    (hγ : Summable (fun d : ℕ => g d * (eulerMascheroniConstant - log d)))
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hm : Summable fun d : ℕ => |g d| * (d : ℝ)^δ)
    {x : ℝ} (hx : 0 < x) :
    |(∑' d : ℕ, g d * (harmonic (⌊x⌋₊/d) : ℝ)) - (∑' d, g d)*log x -
      (∑' d : ℕ, g d*(eulerMascheroniConstant - log d))| ≤
      (∑' d : ℕ, |g d| * (d : ℝ)^δ) * ((1 + δ⁻¹)*x^(-δ)) := by
  rw [harmonic_convolution_remainder g₀ hg hγ hx]
  let E (d : ℕ) := g d*((harmonic ⌊x/(d : ℝ)⌋₊ : ℝ) - log (x/d) - eulerMascheroniConstant)
  let K := (1 + δ⁻¹) * x^(-δ)
  have hbound (d : ℕ) : |E d| ≤ (|g d| * (d : ℝ)^δ) * K := by
    by_cases hz : d = 0
    · simp [E, hz, g₀]
    have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    dsimp only [E]
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (harmonic_remainder_le_rpow hδ hδ₁ (div_pos hx hp)) (abs_nonneg _)).trans_eq
    rw [Real.div_rpow hx.le hp.le, Real.rpow_neg hp.le, div_inv_eq_mul]
    dsimp only [K]
    ring
  have hmaj := hm.mul_right K
  have he := Summable.of_nonneg_of_le (fun d => abs_nonneg (E d)) hbound hmaj
  have hnorm := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using he : Summable fun d => ‖E d‖)
  have hh : |∑' d, E d| ≤ ∑' d, |E d| := by simpa only [Real.norm_eq_abs] using hnorm
  exact hh.trans ((he.tsum_le_tsum hbound hmaj).trans_eq (by rw [tsum_mul_right]))

end AnalyticNumberTheory.DirichletSeries
