import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HorizontalPerronIntegral
import AnalyticNumberTheory.DirichletSeries.PerronCutoffLine
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Weights on finite Perron rectangles -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.PrimeDistribution

/-- A depth n at base x at least two absorbs the length of the left contour and
still saves a reciprocal factor n+1. -/
theorem nat_succ_mul_inv_pow_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ((n : ℝ)+1)*(x^n)⁻¹ ≤ 4/((n : ℝ)+1) := by
  have hpow (k : ℕ) : ((k : ℝ)+1)^2 ≤ 4*(2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k ≤ 1
      · interval_cases k <;> norm_num
      · have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
        nlinarith [sq_nonneg ((k : ℝ)-2)]
  have hx₀ : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((n : ℝ)+1)^2 / x^n := by ring
    _ ≤ 4 := (div_le_iff₀ (pow_pos hx₀ n)).mpr ((hpow n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx n) (by norm_num)))

/-- On the logarithmic right abscissa the integrated horizontal weight costs at most 6x. -/
theorem perronCutoffAbscissa_weight_le {x : ℝ} (hx : 2 ≤ x) :
    x^perronCutoffAbscissa x / Real.log x ≤ 6*x := by
  have hx₁ : 1 < x := by linarith
  have hlogx : (1/2 : ℝ) ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hx)
  rw [div_le_iff₀ (Real.log_pos hx₁), rpow_perronCutoffAbscissa hx₁]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left hlogx (by linarith : 0 ≤ 6*x)]

/-- An integral on a line to the left of both -1 and -N saves x⁻ᴺ when the
numerator F is bounded on the segment, for any height T. -/
theorem norm_left_perron_integral_le (F : ℂ → ℂ) {x T a M : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hT : 0 ≤ T) (ha : a ≤ -1) (hN : a ≤ -(N : ℝ)) (hM : 0 ≤ M)
    (H : ∀ t : ℝ, |t| ≤ T → ‖F ((a : ℂ)+t*I)‖ ≤ M) :
    ‖∫ t : ℝ in (-T)..T, F ((a : ℂ)+t*I) * (x : ℂ)^((a : ℂ)+t*I) / ((a : ℂ)+t*I)‖ ≤
      2*T*M*(x^N)⁻¹ := by
  have hx₀ := zero_lt_one.trans_le hx
  have hp : x^a ≤ (x^N)⁻¹ := by
    simpa [Real.rpow_neg hx₀.le] using Real.rpow_le_rpow_of_exponent_le hx hN
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    (f := fun t : ℝ => F ((a : ℂ)+t*I) * (x : ℂ)^((a : ℂ)+t*I) / ((a : ℂ)+t*I))
    (C := M*(x^N)⁻¹) (by
      intro t ht
      have hmem : t ∈ Icc (-T) T :=
        Ioc_subset_Icc_self (by simpa [uIoc_of_le (by linarith : -T ≤ T)] using ht)
      have hden : 1 ≤ ‖(a : ℂ)+t*I‖ := by
        apply le_trans _ (Complex.abs_re_le_norm _)
        simpa [abs_of_nonpos (by linarith : a ≤ 0)] using (by linarith : (1:ℝ) ≤ -a)
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
      apply (div_le_self (by positivity) hden).trans
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      exact mul_le_mul (H t (abs_le.mpr hmem)) hp (Real.rpow_nonneg hx₀.le _) hM)
  rw [abs_of_nonneg (by linarith : 0 ≤ T- -T)] at h
  exact h.trans_eq (by ring)

/-- The normalized sum of three oriented Perron edges is bounded by the sum of
their norms, since the denominator has norm 2π. -/
theorem norm_normalized_perron_edges_le (P M W : ℂ) :
    ‖(P-M+I*W)/(2*Real.pi*I)‖ ≤ ‖P‖+‖M‖+‖W‖ := by
  have hden : 1 ≤ ‖(2*Real.pi*I : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  calc
    _ ≤ ‖P-M+I*W‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) hden
    _ ≤ ‖P-M‖+‖I*W‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul, norm_I, one_mul]; exact add_le_add (norm_sub_le _ _) le_rfl

end AnalyticNumberTheory.PrimeDistribution
