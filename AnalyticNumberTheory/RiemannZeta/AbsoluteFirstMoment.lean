import AnalyticNumberTheory.AnalyticTools.SeparatedFrequencyIntegral
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # First vertical moments of zeta in its half-plane of absolute convergence -/

noncomputable section

open Complex Real MeasureTheory
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.RiemannZeta

/-- On any line to the right of one, subtracting the constant coefficient
leaves an exponential expansion with logarithmic frequencies of magnitude
at least log 2. -/
theorem riemannZeta_sub_one_eq_exponentialSeries {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    riemannZeta ((σ : ℂ) + (t : ℂ) * I) - 1 =
      exponentialSeries (fun n : ℕ => (((n : ℝ) + 2) ^ (-σ) : ℝ))
        (fun n : ℕ => -Real.log ((n : ℝ) + 2)) t := by
  let s := (σ : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by simpa [s] using hσ
  have hsumm : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  change riemannZeta s - 1 = _
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsumm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  apply tsum_congr
  intro n
  let x : ℝ := (n : ℝ) + 2
  have hx : 0 < x := by dsimp [x]; positivity
  have he : ((n + 1 : ℕ) : ℂ) + 1 = (x : ℂ) := by dsimp [x]; push_cast; ring
  rw [he, one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
  change Complex.exp (Complex.log (x : ℂ) * (-s)) =
    ((x ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-Real.log x * t : ℝ) : ℂ) * I)
  rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.ofReal_log hx.le]
  congr 1
  dsimp only [s]
  push_cast
  ring

/-- On every vertical line Re s=σ>1 the integral differs from the oriented
interval length by at most (2/log 2) times the absolute tail after n=1.
In particular the error is independent of both endpoints. -/
theorem norm_integral_riemannZeta_sub_length_of_one_lt {σ : ℝ} (hσ : 1 < σ) (a b : ℝ) :
    ‖(∫ t : ℝ in a..b, riemannZeta ((σ : ℂ) + (t : ℂ) * I)) - ((b - a : ℝ) : ℂ)‖ ≤
      (2 / Real.log 2) * ∑' n : ℕ, ((n : ℝ) + 2) ^ (-σ) := by
  let c (n : ℕ) : ℂ := (((n : ℝ) + 2) ^ (-σ) : ℝ)
  let ω (n : ℕ) := -Real.log ((n : ℝ) + 2)
  have hc (n : ℕ) : ‖c n‖ = ((n : ℝ) + 2) ^ (-σ) := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hsum : Summable (fun n => ‖c n‖) := by
    simp only [hc]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith))
  have hgap (n : ℕ) : Real.log 2 ≤ |ω n| := by
    have hx : 2 ≤ (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [ω]
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by norm_num) hx
  have hf : Continuous (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (differentiableAt_riemannZeta ?_).continuousAt.comp
      (show ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) t by fun_prop)
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have H := norm_integral_exponentialSeries_le_of_gap c ω hsum
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hgap a b
  simp only [hc] at H
  convert H using 2
  calc
    _ = ∫ t : ℝ in a..b, riemannZeta ((σ : ℂ) + (t : ℂ) * I) - 1 := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) intervalIntegrable_const,
        intervalIntegral.integral_const, Complex.real_smul, mul_one]
    _ = _ := intervalIntegral.integral_congr fun t _ => riemannZeta_sub_one_eq_exponentialSeries hσ t

end AnalyticNumberTheory.RiemannZeta
