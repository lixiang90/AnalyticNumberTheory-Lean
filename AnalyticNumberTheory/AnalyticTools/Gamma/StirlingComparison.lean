import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingDifferenceSign

/-! # Majorizing the complex Stirling remainder by its value on the real axis -/

noncomputable section
open Complex MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- On the slit plane the difference integral is bounded by its value at the
positive modulus times a single power of the secant of the half argument. -/
theorem norm_stirlingDifference_le_real {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    {s : ℂ} (hs : s ∈ slitPlane) :
    ‖stirlingDifference (2*m) p s‖ ≤
      |stirlingDifferenceReal (2*m) p ‖s‖| / Real.cos (s.arg/2)^(p+1) := by
  let c := Real.cos (s.arg/2)
  let B := bernoulliKernel (2*m)
  let A := (-1:ℝ)^(m+1)
  have hc : 0 < c := cos_half_arg_pos_of_mem_slitPlane hs
  have hr := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have ha : ∀ y : ℝ, 0 ≤ A*y → |y| = A*y := by
    intro y hy
    simpa only [A, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using abs_of_nonneg hy
  rw [ha _ (stirlingDifferenceReal_sign hm hp hr).le, stirlingDifferenceReal,
    ← integral_const_mul, ← integral_div, stirlingDifference]
  apply norm_integral_le_of_norm_le
    (((integrableOn_stirlingDifferenceReal (2*m) hp hr).const_mul A).div_const _)
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have hpos := mul_pos hc (add_pos ht hr)
  rw [norm_div, norm_real, Real.norm_eq_abs, norm_pow]
  calc
    _ ≤ |B 0 - B t| / (c*(t+‖s‖))^(p+1) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hpos _)
        (pow_le_pow_left₀ hpos.le (cos_half_arg_mul_le_norm_ofReal_add hs ht.le) _)
    _ = _ := by
      rw [ha _ (bernoulliKernel_even_sub_nonneg hm t), mul_pow]
      rw [← div_div]
      dsimp only [B, c]
      ring

/-- A strict bound for the difference integral with no additional unit in the
angular factor. It applies to both log Gamma and digamma remainders. -/
theorem norm_stirlingDifference_lt {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    {s : ℂ} (hs : s ∈ slitPlane) :
    ‖stirlingDifference (2*m) p s‖ <
      |bernoulliKernel (2*m) 0| / ((p:ℝ)*‖s‖^p) / Real.cos (s.arg/2)^(p+1) :=
  (norm_stirlingDifference_le_real hm hp hs).trans_lt
    (div_lt_div_of_pos_right (abs_stirlingDifferenceReal_lt hm hp
      (norm_pos_iff.mpr (slitPlane_ne_zero hs))) (pow_pos (cos_half_arg_pos_of_mem_slitPlane hs) _))

end AnalyticNumberTheory.AnalyticTools.Gamma
