import AnalyticNumberTheory.AnalyticTools.Summation.EndpointFourier
import AnalyticNumberTheory.ExponentialSums.LinearAndWeyl

/-! # Poisson summation on a finite interval with equal endpoint values

Periodize the finitely many unit cells. The common endpoint value makes
their sum continuous on the circle, and the Fourier coefficients are the
oscillatory integrals over the entire interval.
-/

noncomputable section

open Finset Real Complex MeasureTheory AddCircle
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.ExponentialSums

/-- Exact Poisson summation on [0,q] for a function with a continuous first
derivative and equal endpoint values. The sample at the common endpoint is
counted once and the series of Fourier integrals converges absolutely. -/
theorem hasSum_finiteIntervalPoisson (q : ℕ) {F F' : ℝ → ℂ} (hend : F q = F 0)
    (hd : ∀ t ∈ Set.Icc 0 (q : ℝ), HasDerivAt F (F' t) t)
    (hc : ContinuousOn F' (Set.Icc 0 (q : ℝ))) :
    HasSum (fun k : ℤ => ∫ t in (0 : ℝ)..q, e (-(k : ℝ) * t) * F t)
      (∑ r ∈ range q, F r) := by
  let G (t : ℝ) := ∑ r ∈ range q, F (t + r)
  let D (t : ℝ) := ∑ r ∈ range q, F' (t + r)
  have hcell {r : ℕ} (hr : r ∈ range q) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
      t + r ∈ Set.Icc 0 (q : ℝ) := by
    have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hr)
    exact ⟨add_nonneg ht.1 (Nat.cast_nonneg _), by linarith [ht.2]⟩
  have hGd (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt G (D t) t := by
    apply HasDerivAt.fun_sum
    intro r hr
    simpa only [Function.comp_def, one_smul] using
      (hd (t + r) (hcell hr ht)).scomp t ((hasDerivAt_id' t).add_const (r : ℝ))
  have hDc : ContinuousOn D (Set.Icc 0 1) := by
    apply continuousOn_finsetSum
    intro r hr
    exact hc.comp (continuous_id.add continuous_const).continuousOn (fun _ ht => hcell hr ht)
  have hGend : G 1 = G 0 := by
    have H := (sum_range_succ' (fun r : ℕ => F r) q).symm.trans (sum_range_succ _ _)
    rw [hend] at H
    simpa [G, Nat.cast_succ, add_comm] using add_right_cancel H
  have H := hasSum_fourierCoeffOn_of_equal_endpoints hGend hGd hDc
  have hFc : ContinuousOn F (Set.Icc 0 (q : ℝ)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcoeff (k : ℤ) : fourierCoeffOn zero_lt_one G k =
      ∫ t in (0 : ℝ)..q, e (-(k : ℝ) * t) * F t := by
    let K (t : ℝ) := e (-(k : ℝ) * t) * F t
    have hE : Continuous (fun t : ℝ => e (-(k : ℝ) * t)) := by unfold e; fun_prop
    have hshift (r : ℕ) (t : ℝ) : K (t + r) = e (-(k : ℝ) * t) * F (t + r) := by
      dsimp only [K]
      rw [show -(k : ℝ) * (t + r) = -(k : ℝ) * t + ((-k * (r : ℤ) : ℤ) : ℝ) by push_cast; ring,
        e_add_int]
    have hint (r : ℕ) (hr : r ∈ range q) :
        IntervalIntegrable (fun t : ℝ => e (-(k : ℝ) * t) * F (t + r)) volume 0 1 :=
      (hE.continuousOn.mul (hFc.comp (continuous_id.add continuous_const).continuousOn
        (fun _ ht => hcell hr ht))).intervalIntegrable_of_Icc zero_le_one
    have hcG : fourierCoeffOn zero_lt_one G k = ∫ t in (0 : ℝ)..1, e (-(k : ℝ) * t) * G t := by
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [smul_eq_mul, fourier_coe_apply, e]
      congr 2
      push_cast
      ring
    rw [hcG]
    simp only [G, mul_sum]
    rw [intervalIntegral.integral_finsetSum hint]
    calc
      _ = ∑ r ∈ range q, ∫ t in (r : ℝ)..((r + 1 : ℕ) : ℝ), K t := by
        apply sum_congr rfl
        intro r _
        simp_rw [← hshift]
        simpa only [zero_add, Nat.cast_succ, add_comm (1 : ℝ) (r : ℝ)] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := 1) K (r : ℝ))
      _ = _ := by
        apply intervalIntegral.sum_integral_adjacent_intervals (a := fun r : ℕ => (r : ℝ))
        intro r hr
        apply (hE.continuousOn.mul hFc).mono _ |>.intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ r)
        exact Set.Icc_subset_Icc (Nat.cast_nonneg r) (by exact_mod_cast Nat.succ_le_of_lt hr)
  simpa only [← funext hcoeff, G, zero_add] using H

end AnalyticNumberTheory.ExponentialSums
