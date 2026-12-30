import AnalyticNumberTheory.DirichletSeries.SignedOrderComparison

/-! # Signed vertical orders of powers and exponentials -/

noncomputable section
open Complex
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.DirichletSeries

/-- If the norm of F is exactly a real power of the distance to zero, the signed
vertical order is that exponent, including when it is strictly negative. -/
theorem signedVerticalOrder_of_norm_rpow {F : ℂ → ℂ} {μ : ℝ}
    (h : ∀ z : ℂ, ‖F z‖ = ‖z‖ ^ μ) (x : ℝ) : signedVerticalOrder F x = μ := by
  apply signedVerticalOrder_eq_of_power_bounds (T := max 1 |x|)
    (c := min 1 ((2:ℝ)^μ)) (C := max 1 ((2:ℝ)^μ)) (by positivity)
  intro t ht
  let z := (x:ℂ)+t*I
  have ht0 := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hlo : |t| ≤ ‖z‖ := by simpa [z] using abs_im_le_norm z
  have hhi : ‖z‖ ≤ 2 * |t| := by
    have hz : ‖z‖ ≤ |x|+|t| := by simpa [z] using norm_le_abs_re_add_abs_im z
    linarith only [hz,(le_max_right _ _).trans ht]
  have hp := Real.rpow_pos_of_pos ht0 μ
  rw [h]
  change min 1 ((2:ℝ)^μ) * |t|^μ ≤ ‖z‖^μ ∧ ‖z‖^μ ≤ max 1 ((2:ℝ)^μ) * |t|^μ
  rcases le_total 0 μ with hm|hm
  · constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans ?_
      rw [one_mul]
      exact Real.rpow_le_rpow ht0.le hlo hm
    · refine (Real.rpow_le_rpow (norm_nonneg _) hhi hm).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht0.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
  · constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans ?_
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht0.le]
      exact Real.rpow_le_rpow_of_nonpos (ht0.trans_le hlo) hhi hm
    · refine (Real.rpow_le_rpow_of_nonpos ht0 hlo hm).trans ?_
      exact le_mul_of_one_le_left hp.le (le_max_left _ _)

/-- The principal power with any real exponent μ has signed order μ on every line. -/
theorem signedVerticalOrder_cpow_real (μ x : ℝ) :
    signedVerticalOrder (fun z => z ^ (μ:ℂ)) x = μ :=
  signedVerticalOrder_of_norm_rpow (fun z => norm_cpow_real z μ) x

/-- In particular, a negative integer power exhibits a negative finite order. -/
theorem signedVerticalOrder_zpow (n : ℤ) (x : ℝ) :
    signedVerticalOrder (fun z => z^n) x = ((n:ℝ) : EReal) :=
  signedVerticalOrder_of_norm_rpow
    (fun z => (norm_zpow z n).trans (Real.rpow_intCast _ _).symm) x

/-- The exponential is constant in modulus on every vertical line, of order zero. -/
theorem signedVerticalOrder_exp (x : ℝ) : signedVerticalOrder exp x = 0 := by
  rw [← EReal.coe_zero]
  apply signedVerticalOrder_eq_of_power_bounds (T := 1) (C := Real.exp x) (Real.exp_pos x)
  intro t _
  simp [norm_exp]

/-- The Gaussian evaluated along vertical lines decays faster than all inverse powers. -/
theorem signedVerticalOrder_exp_sq (x : ℝ) :
    signedVerticalOrder (fun z => exp (z^2)) x = ⊥ := by
  apply signedVerticalOrder_eq_bot_iff.mpr
  intro μ
  refine ⟨Real.exp (x^2),max 1 |μ|,(Real.exp_pos _).le,le_max_left _ _,fun t ht => ?_⟩
  have h₁ : 1 ≤ |t| := (le_max_left _ _).trans ht
  have h₂ : |μ| ≤ |t| := (le_max_right _ _).trans ht
  have h₃ := rpow_le_exp_abs_mul_height h₁ (-μ)
  rw [abs_neg, Real.rpow_neg (abs_nonneg _)] at h₃
  have h₄ : Real.exp (-(t^2)) ≤ |t|^μ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) _)]
    refine h₃.trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg t)).trans_eq
      ((sq |t|).symm.trans (sq_abs t))
  have he : (((x:ℂ)+t*I)^2).re = x^2 - t^2 := by simp [pow_two, mul_re]
  change ‖exp (((x:ℂ)+t*I)^2)‖ ≤ Real.exp (x^2) * |t|^μ
  rw [norm_exp, he, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (x^2)).le

end AnalyticNumberTheory.DirichletSeries
