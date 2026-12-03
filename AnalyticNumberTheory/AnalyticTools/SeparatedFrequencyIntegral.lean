import AnalyticNumberTheory.AnalyticTools.ExponentialMeans

/-! # Interval integrals of exponential expansions separated from zero frequency -/

noncomputable section

open Complex Real MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools

/-- A nonzero Fourier mode has interval integral at most 2/|r| in norm,
uniformly in both endpoints. -/
theorem norm_integral_exp_frequency_le {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    ‖∫ t : ℝ in a..b, Complex.exp ((r * t : ℝ) * I)‖ ≤ 2 / |r| := by
  let c : ℂ := (r : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  have he (t : ℝ) : Complex.exp ((r * t : ℝ) * I) = Complex.exp (c * t) := by
    dsimp only [c]
    rw [Complex.ofReal_mul]
    congr 1
    ring
  simp only [he, integral_exp_mul_complex hc, norm_div]
  have hc' : ‖c‖ = |r| := by simp [c, Real.norm_eq_abs]
  rw [hc']
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ ‖Complex.exp (c * b)‖ + ‖Complex.exp (c * a)‖ := norm_sub_le ..
    _ = 2 := by rw [← he, ← he, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- If the frequencies of an absolutely summable expansion stay at least δ
away from zero, its integral on every oriented interval is bounded by
(2/δ) times the sum of the absolute coefficients. -/
theorem norm_integral_exponentialSeries_le_of_gap {ι : Type*} [Countable ι]
    (c : ι → ℂ) (ω : ι → ℝ) (hc : Summable (fun j => ‖c j‖))
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ j, δ ≤ |ω j|) (a b : ℝ) :
    ‖∫ t : ℝ in a..b, exponentialSeries c ω t‖ ≤ (2 / δ) * ∑' j, ‖c j‖ := by
  rw [integral_exponentialSeries c ω hc, ← tsum_mul_left]
  have hsum := hc.mul_left (2 / δ)
  have hterm (j : ι) :
      ‖c j * ∫ t : ℝ in a..b, Complex.exp ((ω j * t : ℝ) * I)‖ ≤ (2 / δ) * ‖c j‖ := by
    rw [norm_mul, mul_comm (2 / δ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_integral_exp_frequency_le (abs_pos.mp (hδ.trans_le (hgap j))) a b).trans
      (div_le_div_of_nonneg_left (by norm_num) hδ (hgap j))
  exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)).trans
    (Summable.tsum_le_tsum hterm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm) hsum)

end AnalyticNumberTheory.AnalyticTools
