import AnalyticNumberTheory.SieveMethods.SelbergWeightMeans
import AnalyticNumberTheory.DirichletSeries.HarmonicConvolutionRemainders

/-! # Power saving in the unrestricted Selberg denominator -/

noncomputable section
open Finset Real
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.SieveMethods

/-- The squarefree reciprocal-totient sum is log x plus its Euler-product
constant with error O(x⁻ᵟ) for every 0 < δ < 1/2, uniformly for x > 0. -/
theorem abs_selbergDenominator_sub_log_constant_of_lt_half {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1/2) :
    ∃ C > 0, ∀ {x : ℝ}, 0 < x →
      |selbergDenominator x - log x - selbergDenominatorConstant| ≤ C * x^(-δ) := by
  let g := selbergNormalizedCoefficient 0
  have hm := selbergMeanCoefficient_moments (c := 0) (le_refl _) (by norm_num)
  have hg : Summable g := hm.1.of_abs
  have hγ : Summable (fun d : ℕ => g d * (eulerMascheroniConstant - log d)) := by
    simp_rw [mul_sub]
    exact (hg.mul_right _).sub hm.2.of_abs
  have hq : Summable fun d : ℕ => |g d| * (d : ℝ)^δ := by
    apply (selbergMeanCoefficient_summable_at (c := 0) (s := 1-δ) (le_refl _) (by norm_num) (by linarith) (by linarith)).congr
    intro d
    by_cases hd : d = 0
    · simp [hd, g, selbergNormalizedCoefficient]
    have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    simp only [g, selbergNormalizedCoefficient, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hp.le _), div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg_one, ← Real.rpow_add hp]
    rw [show (-1 : ℝ) + δ = -(1-δ) by ring]
  let M := ∑' d : ℕ, |g d| * (d : ℝ)^δ
  have hM : 0 ≤ M := tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨(1+δ⁻¹)*(1+M), by positivity, ?_⟩
  intro x hx
  have H := abs_harmonic_convolution_remainder (g := g) (by simp [g, selbergNormalizedCoefficient])
    hg hγ hδ (by linarith) hq hx
  change |(∑' d : ℕ, selbergNormalizedCoefficient 0 d * (harmonic (⌊x⌋₊/d) : ℝ)) -
    (∑' d : ℕ, selbergNormalizedCoefficient 0 d) * log x -
    (∑' d : ℕ, selbergNormalizedCoefficient 0 d * (eulerMascheroniConstant-log d))| ≤ M * _ at H
  rw [← selbergDenominator_eq_harmonic_convolution, tsum_selbergNormalizedCoefficient_zero,
    one_mul, tsum_selbergNormalizedCoefficient_centered] at H
  apply H.trans
  have hp := mul_nonneg (show 0 ≤ 1+δ⁻¹ by positivity) (Real.rpow_nonneg hx.le (-δ))
  nlinarith only [hp]

/-- A uniform quarter-power error in the squarefree reciprocal-totient sum. -/
theorem abs_selbergDenominator_sub_log_constant :
    ∃ C > 0, ∀ {x : ℝ}, 0 < x →
      |selbergDenominator x - log x - selbergDenominatorConstant| ≤ C * x^(-(1/4) : ℝ) :=
  abs_selbergDenominator_sub_log_constant_of_lt_half (by norm_num) (by norm_num)

end AnalyticNumberTheory.SieveMethods
