import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-! # Fourier series with matching endpoint values

A function with a continuous derivative on the unit interval and equal
endpoint values has absolutely summable Fourier coefficients. Its periodic
extension therefore agrees pointwise with its Fourier series, including at
the joined endpoints.
-/

noncomputable section

open Real Complex MeasureTheory AddCircle Set
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A continuously differentiable function on [0,1] with matching endpoint values
has absolutely summable Fourier coefficients. -/
theorem summable_fourierCoeffOn_of_equal_endpoints {F F' : ℝ → ℂ}
    (hF10 : F 1 = F 0) (hF_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) 1)) :
    Summable (fourierCoeffOn zero_lt_one F) := by
  have hF'_int : IntervalIntegrable F' volume 0 1 := hF'_cont.intervalIntegrable_of_Icc zero_le_one
  have hsq_inv : Summable fun n : ℤ => ((n : ℝ) ^ 2)⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simp [Real.summable_nat_pow_inv.mpr one_lt_two]
  have hF'_L2 : MemLp F' 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
    have hmeas : AEStronglyMeasurable F' (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hF'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact MemLp.of_bound hmeas C
      ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => hC z (Set.Ioc_subset_Icc_self hz))
  have hparseval : Summable fun n : ℤ => ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2 :=
    (hasSum_sq_fourierCoeffOn zero_lt_one hF'_L2).summable
  have h_sum_norm : Summable fun n : ℤ => ‖fourierCoeffOn zero_lt_one F n‖ := by
    have hzero : Summable fun n : ℤ => if n = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0 :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn => by
        simp only [Finset.mem_singleton] at hn
        simp [hn]
    have hdom : Summable fun n : ℤ =>
        (4 * Real.pi)⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2) +
          if n = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0 :=
      ((hsq_inv.add hparseval).mul_left _).add hzero
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    by_cases hn : n = 0
    · subst hn
      have hpos1 : 0 ≤ (4 * Real.pi)⁻¹ * ((((0 : ℤ) : ℝ) ^ 2)⁻¹ +
          ‖fourierCoeffOn zero_lt_one F' 0‖ ^ 2) := by positivity
      have hif : (if (0 : ℤ) = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0) = ‖fourierCoeffOn zero_lt_one F 0‖ := rfl
      rw [hif]
      exact le_add_of_nonneg_left hpos1
    · have hibp := fourierCoeffOn_of_hasDerivAt zero_lt_one hn hF_deriv hF'_int
      simp only [hF10, sub_self, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
        sub_zero, one_mul] at hibp
      rw [hibp, norm_mul, norm_neg]
      have hdenom : ‖(1 : ℂ) / (-2 * Real.pi * Complex.I * n)‖ =
          (2 * Real.pi * |(n : ℝ)|)⁻¹ := by
        rw [one_div, norm_inv, norm_mul, norm_mul, norm_mul, norm_neg,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
      rw [hdenom]
      have hpi : 0 < 2 * Real.pi := by positivity
      have ham : |(n : ℝ)|⁻¹ * ‖fourierCoeffOn zero_lt_one F' n‖ ≤
          2⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2) := by
        have hsq : 0 ≤ (|(n : ℝ)|⁻¹ - ‖fourierCoeffOn zero_lt_one F' n‖) ^ 2 := sq_nonneg _
        have hsq_id : (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
        nlinarith [hsq, hsq_id]
      calc (2 * Real.pi * |(n : ℝ)|)⁻¹ * ‖fourierCoeffOn zero_lt_one F' n‖
          = (2 * Real.pi)⁻¹ * (|(n : ℝ)|⁻¹ * ‖fourierCoeffOn zero_lt_one F' n‖) := by
              rw [mul_inv]; ring
        _ ≤ (2 * Real.pi)⁻¹ * (2⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left ham (inv_nonneg.mpr hpi.le)
        _ = (4 * Real.pi)⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2) +
              if n = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0 := by
              simp only [hn, ite_false, add_zero]
              ring
  exact h_sum_norm.of_norm

/-- The Fourier series on the unit interval sums to the common endpoint value. -/
theorem hasSum_fourierCoeffOn_of_equal_endpoints {F F' : ℝ → ℂ}
    (hF10 : F 1 = F 0) (hF_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) 1)) :
    HasSum (fourierCoeffOn zero_lt_one F) (F 0) := by
  have hc : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
  let G : C(UnitAddCircle, ℂ) :=
    ⟨AddCircle.liftIco 1 0 F, AddCircle.liftIco_zero_continuous hF10.symm hc⟩
  have hcoeff (n : ℤ) : fourierCoeff G n = fourierCoeffOn zero_lt_one F n := by
    change fourierCoeff (AddCircle.liftIco 1 0 F) n = _
    simpa only [zero_add] using (fourierCoeff_liftIco_eq (T := 1) (a := 0) F n)
  have hs : Summable (fourierCoeff G) := by
    simp_rw [funext hcoeff]
    exact summable_fourierCoeffOn_of_equal_endpoints hF10 hF_deriv hF'_cont
  have H := has_pointwise_sum_fourier_series_of_summable hs (0 : UnitAddCircle)
  have hG : G 0 = F 0 := AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := 0)
    (by simp : (0 : ℝ) ∈ Set.Ico 0 (0 + 1))
  simpa only [hcoeff, fourier_eval_zero, smul_eq_mul, mul_one, hG] using H

end AnalyticNumberTheory.AnalyticTools.Summation
