import AnalyticNumberTheory.AnalyticTools.ShiftedIntegratedPoles
import AnalyticNumberTheory.AnalyticTools.Summation.Abel
import AnalyticNumberTheory.DirichletSeries.SymmetricLogDifference

/-! # The first linear mean of Dirichlet coefficients

The weight at an integer n is x−n. Taking the exponential shift at −1 turns
the first logarithmic mean into the negative of this linear mean.
-/

noncomputable section

open Complex MeasureTheory
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletSeries

/-- The unnormalized first Riesz mean with linear weight, including every positive integer
up to x. An integer at the upper endpoint contributes zero. -/
def linearWeightedSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x : ℂ) - n)

/-- The first linear mean integrates the inclusive partial sums in the original variable. -/
theorem linearWeightedSum_eq_integral (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    linearWeightedSum a x = ∫ t in (1 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n := by
  have h := abel_summation_Icc_one_hasDerivAt a (f := fun t : ℝ => (t : ℂ))
    (f' := fun _ => 1) hx (fun t _ => (hasDerivAt_id (t : ℂ)).comp_ofReal) continuousOn_const
  simp only [mul_one, Complex.ofReal_natCast] at h
  simp only [linearWeightedSum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linear_combination -h

private theorem integral_exp_ramp {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    (∫ t in (0 : ℝ)..u, Complex.exp (t : ℂ) * ((max (t-v) 0 : ℝ) : ℂ)) =
      Complex.exp (u : ℂ) * ((u : ℂ) - v - 1) + Complex.exp (v : ℂ) := by
  let f (t : ℝ) := Complex.exp (t : ℂ) * ((max (t-v) 0 : ℝ) : ℂ)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hzero : (∫ t in (0 : ℝ)..v, f t) = 0 := by
    calc
      _ = ∫ _t in (0 : ℝ)..v, (0 : ℂ) := intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hv] at ht
        simp [f, max_eq_right (sub_nonpos.mpr ht.2)]
      _ = 0 := by simp
  have hright : (∫ t in v..u, f t) = ∫ t in v..u, Complex.exp (t : ℂ) * ((t : ℂ)-v) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hvu] at ht
    simp [f, max_eq_left (sub_nonneg.mpr ht.1)]
  let A (t : ℝ) := Complex.exp (t : ℂ) * ((t : ℂ)-v-1)
  have hd (t : ℝ) : HasDerivAt A (Complex.exp (t : ℂ) * ((t : ℂ)-v)) t := by
    have h := (Complex.hasDerivAt_exp (t : ℂ)).mul (((hasDerivAt_id (t : ℂ)).sub_const (v : ℂ)).sub_const 1)
    apply h.comp_ofReal.congr_deriv
    simp [id]; ring
  change (∫ t in (0 : ℝ)..u, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 v) (hc.intervalIntegrable v u),
    hzero, zero_add, hright, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t : ℝ => Complex.exp (t : ℂ)*((t:ℂ)-v)) by fun_prop).intervalIntegrable ..)]
  simp [A]

/-- At shift −1, each logarithmic ramp beginning at log n gives the ordinary weight
n−x. This identity holds for arbitrary complex coefficients and all real x ≥ 1. -/
theorem exponentialShiftOfPrimitive_neg_one_logWeightedSum (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    exponentialShiftOfPrimitive (-1) (Real.log x) (fun t => logWeightedSum a (Real.exp t)) =
      -linearWeightedSum a x := by
  let u := Real.log x
  let S := Finset.Icc 1 ⌊x⌋₊
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hu : 0 ≤ u := Real.log_nonneg hx
  have he : Real.exp u = x := Real.exp_log hx₀
  have hc : Complex.exp (u : ℂ) = (x : ℂ) := by rw [← Complex.ofReal_exp, he]
  let w (n : ℕ) (t : ℝ) : ℂ := (max (t-Real.log n) 0 : ℝ)
  let f (n : ℕ) (t : ℝ) := Complex.exp (t : ℂ) * w n t
  have hsum (t : ℝ) (ht : t ≤ u) : logWeightedSum a (Real.exp t) = ∑ n ∈ S, a n*w n t :=
    logWeightedSum_exp_eq_sum_max a t (Nat.floor_mono ((Real.exp_le_exp.mpr ht).trans_eq he))
  have hi : (∫ t in (0 : ℝ)..u, Complex.exp (t : ℂ)*logWeightedSum a (Real.exp t)) =
      ∑ n ∈ S, a n*(∫ t in (0 : ℝ)..u, f n t) := by
    calc
      _ = ∫ t in (0 : ℝ)..u, ∑ n ∈ S, a n*f n t := by
        apply intervalIntegral.integral_congr
        intro t ht
        change Complex.exp (t : ℂ)*logWeightedSum a (Real.exp t) = ∑ n ∈ S, a n*f n t
        rw [hsum t ((Set.uIcc_of_le hu ▸ ht).2), Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by dsimp [f]; ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun n _ =>
          (show Continuous (fun t => a n*f n t) by dsimp [f,w]; fun_prop).intervalIntegrable ..)]
        simp_rw [intervalIntegral.integral_const_mul]
  change exponentialShiftOfPrimitive (-1) u _ = _
  unfold exponentialShiftOfPrimitive
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, neg_one_mul, neg_one_sq]
  rw [hi, hsum u le_rfl, Finset.mul_sum, ← Finset.sum_add_distrib, linearWeightedSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hn'
  have hnlog : Real.log n ≤ u := Real.log_le_log hn₀ ((Nat.le_floor_iff hx₀.le).mp hn₂)
  have hen : Complex.exp (Real.log n : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hn₀, Complex.ofReal_natCast]
  rw [show (∫ t in (0 : ℝ)..u, f n t) = _ from integral_exp_ramp (Real.log_nonneg hn') hnlog,
    hc, hen]
  simp only [w, max_eq_left (sub_nonneg.mpr hnlog), Complex.ofReal_sub]
  ring

end AnalyticNumberTheory.DirichletSeries
