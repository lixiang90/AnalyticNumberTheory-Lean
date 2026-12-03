import AnalyticNumberTheory.SieveMethods.SelbergWeightMeans
import AnalyticNumberTheory.DirichletSeries.HarmonicConvolutionRemainders

/-! # Power saving in the unrestricted Selberg denominator -/

noncomputable section
open Finset Real
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.SieveMethods

/-- The squarefree reciprocal-totient sum is log x plus its prime-sum
constant with a uniform O(x⁻¹ᐟ⁴) error, including the interval 0 < x < 1. -/
theorem abs_selbergDenominator_sub_log_constant :
    ∃ C > 0, ∀ {x : ℝ}, 0 < x →
      |selbergDenominator x - log x - selbergDenominatorConstant| ≤ C * x^(-(1/4) : ℝ) := by
  let g := selbergNormalizedCoefficient 0
  have hm := selbergMeanCoefficient_moments (c := 0) (le_refl _) (by norm_num)
  have hg : Summable g := hm.1.of_abs
  have hγ : Summable (fun d : ℕ => g d * (eulerMascheroniConstant - log d)) := by
    simp_rw [mul_sub]
    exact (hg.mul_right _).sub hm.2.of_abs
  have hq : Summable fun d : ℕ => |g d| * (d : ℝ)^(1/4 : ℝ) := by
    apply (selbergMeanCoefficient_summable (c := 0) (le_refl _) (by norm_num)).congr
    intro d
    by_cases hd : d = 0
    · simp [hd, g, selbergNormalizedCoefficient]
    have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    simp only [g, selbergNormalizedCoefficient, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hp.le _), div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg_one, ← Real.rpow_add hp]
    norm_num
  let M := ∑' d : ℕ, |g d| * (d : ℝ)^(1/4 : ℝ)
  have hM : 0 ≤ M := tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨5*(1+M), by positivity, ?_⟩
  intro x hx
  have H := abs_harmonic_convolution_remainder (g := g) (by simp [g, selbergNormalizedCoefficient])
    hg hγ (by norm_num : (0 : ℝ) < 1/4) (by norm_num) hq hx
  change |(∑' d : ℕ, selbergNormalizedCoefficient 0 d * (harmonic (⌊x⌋₊/d) : ℝ)) -
    (∑' d : ℕ, selbergNormalizedCoefficient 0 d) * log x -
    (∑' d : ℕ, selbergNormalizedCoefficient 0 d * (eulerMascheroniConstant-log d))| ≤ M * _ at H
  rw [← selbergDenominator_eq_harmonic_convolution, tsum_selbergNormalizedCoefficient_zero,
    one_mul, tsum_selbergNormalizedCoefficient_centered] at H
  apply H.trans
  norm_num
  nlinarith only [Real.rpow_nonneg hx.le (-(1/4) : ℝ)]

end AnalyticNumberTheory.SieveMethods
