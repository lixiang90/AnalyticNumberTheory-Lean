import AnalyticNumberTheory.RiemannZeta.AbsoluteFirstMoment
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The disk about one containing zeta in the right half-plane -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- In Re(s) ≥ 2 the zeta function belongs to the closed disk about one
of radius ζ(2) − 1. Equality holds at the real point s = 2. -/
theorem norm_riemannZeta_sub_one_le_basel {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ π ^ 2 / 6 - 1 := by
  let a (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 2) ^ 2
  have ha : Summable a := by
    simpa [a, Nat.cast_add] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  have hsum : ∑' n, a n = π ^ 2 / 6 - 1 := by
    have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
    rw [hasSum_zeta_two.tsum_eq] at h
    norm_num [Finset.sum_range_succ, Nat.cast_add] at h
    simp only [a, one_div]
    linarith
  let v (n : ℕ) : ℂ := ((((n : ℝ) + 2) ^ (-s.re) : ℝ) : ℂ) *
    Complex.exp (((-Real.log ((n : ℝ) + 2) * s.im : ℝ) : ℂ) * I)
  have hterm (n : ℕ) : ‖v n‖ ≤ a n := by
    have hp : 0 < (n : ℝ) + 2 := by positivity
    simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
      Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]
    calc
      _ ≤ ((n : ℝ) + 2) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      _ = a n := by rw [Real.rpow_neg hp.le]; norm_num [a, one_div]
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (v n)) hterm ha
  have he := riemannZeta_sub_one_eq_exponentialSeries (by linarith : 1 < s.re) s.im
  rw [Complex.re_add_im] at he
  change riemannZeta s - 1 = ∑' n, v n at he
  rw [he, ← hsum]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hterm ha)

/-- In the half-plane Re(s) ≥ 2 both the real part and modulus of zeta
exceed 1/4, and the modulus is strictly less than 7/4. -/
theorem riemannZeta_right_half_plane_disk {s : ℂ} (hs : 2 ≤ s.re) :
    1 / 4 < (riemannZeta s).re ∧ 1 / 4 < ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ < 7 / 4 := by
  have h := norm_riemannZeta_sub_one_le_basel hs
  have hπ : π ^ 2 / 6 - 1 < 3 / 4 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos, mul_pos (sub_pos.mpr Real.pi_lt_d2) (by linarith [Real.pi_pos] : 0 < 3.15 + π)]
  have hre := (neg_abs_le (riemannZeta s - 1).re).trans' (neg_le_neg (Complex.abs_re_le_norm _))
  rw [Complex.sub_re, Complex.one_re] at hre
  have hr : 1 / 4 < (riemannZeta s).re := by linarith only [hre, h, hπ]
  have ht := norm_add_le (riemannZeta s - 1) 1
  rw [sub_add_cancel, norm_one] at ht
  exact ⟨hr, hr.trans_le (Complex.re_le_norm _), by linarith⟩

end AnalyticNumberTheory.RiemannZeta
