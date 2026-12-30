import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryDerivatives

/-! # Sharpness of the factor two in Carathéodory's inequality -/

noncomputable section
open Metric Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- When f(z) = (z-c)^k g(z), the Taylor coefficient of index k equals g(c). -/
theorem taylorCoeff_of_pow_mul (k : ℕ) {c : ℂ} {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball c R)) :
    iteratedDeriv k (fun z => (z-c)^k * g z) c / (k.factorial:ℂ) = g c := by
  have hr := half_pos hR
  have h₁ := hg.diffContOnCl_ball (closedBall_subset_ball (half_lt_self hR))
  have h₂ : DifferentiableOn ℂ (fun z => (z-c)^k * g z) (ball c R) :=
    ((differentiable_id.sub_const c).pow k).differentiableOn.mul hg
  have h₃ := h₂.diffContOnCl_ball (closedBall_subset_ball (half_lt_self hR))
  have h₄ : DiffContOnCl ℂ g (ball c |R/2|) := by rwa [abs_of_pos hr]
  rw [← circleAverage_div_sub_pow k hr h₃, ← h₄.circleAverage]
  refine Real.circleAverage_congr_sphere fun z hz => ?_
  rw [abs_of_pos hr] at hz
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_sphere hz hr.ne')))

/-- A rational function attaining the center coefficient bound on the open unit disk. -/
def caratheodoryExtremal (k : ℕ) (z : ℂ) : ℂ := z^k * (2/(1+z^k))

private theorem one_add_pow_ne_zero {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    1+z^k ≠ 0 := by
  have h : ‖z^k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (by simpa using hz) hk.ne'
  intro he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at h
  exact lt_irrefl _ h

private theorem differentiableOn_extremal_factor {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (fun z : ℂ => 2/(1+z^k)) (ball (0:ℂ) 1) :=
  (differentiable_const (2:ℂ)).differentiableOn.div ((differentiable_id.pow k).const_add _).differentiableOn
    (fun _ => one_add_pow_ne_zero hk)

/-- All the poles are on the unit circle, so the extremal is holomorphic inside. -/
theorem differentiableOn_caratheodoryExtremal {k : ℕ} (hk : 0 < k) :
    DifferentiableOn ℂ (caratheodoryExtremal k) (ball (0:ℂ) 1) :=
  (differentiable_id.pow k).differentiableOn.mul (differentiableOn_extremal_factor hk)

/-- The extremal has real part strictly less than one throughout the open disk. -/
theorem caratheodoryExtremal_re_lt_one {k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : (caratheodoryExtremal k z).re < 1 := by
  have hn := normSq_pos.mpr (one_add_pow_ne_zero hk hz)
  have ht : normSq (z^k) < 1 := by
    rw [normSq_eq_norm_sq, norm_pow]
    exact pow_lt_one₀ (by positivity) (pow_lt_one₀ (norm_nonneg _) (by simpa using hz) hk.ne') (by decide)
  rw [caratheodoryExtremal, ← mul_div_assoc, div_re, ← add_div, div_lt_iff₀ hn]
  norm_num [normSq_apply, mul_re, mul_im] at ht ⊢
  linarith

/-- At each positive order the normalized Taylor coefficient is exactly two. -/
theorem taylorCoeff_caratheodoryExtremal {k : ℕ} (hk : 0 < k) :
    iteratedDeriv k (caratheodoryExtremal k) 0 / (k.factorial:ℂ) = 2 := by
  unfold caratheodoryExtremal
  simpa [zero_pow hk.ne'] using
    taylorCoeff_of_pow_mul k zero_lt_one (differentiableOn_extremal_factor hk)

/-- No smaller universal constant can bound the normalized coefficients,
even with center value zero and real part strictly below one. -/
theorem two_le_caratheodory_constant {k : ℕ} (hk : 0 < k) {C : ℝ}
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0:ℂ) 1) → f 0 = 0 →
      (∀ z ∈ ball (0:ℂ) 1, (f z).re < 1) → ‖iteratedDeriv k f 0 / (k.factorial:ℂ)‖ ≤ C) :
    2 ≤ C := by
  have he := h _ (differentiableOn_caratheodoryExtremal hk)
    (by simp [caratheodoryExtremal, zero_pow hk.ne']) (fun _ hz => caratheodoryExtremal_re_lt_one hk hz)
  simpa [taylorCoeff_caratheodoryExtremal hk] using he

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
