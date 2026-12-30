import AnalyticNumberTheory.AnalyticTools.Gamma.OrderedProducts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Ordered products with power-summable increments -/

noncomputable section
open Filter Complex Finset
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

variable {u : ℕ → ℂ} {p : ℕ}

/-- Absolute summability of the increments and nonvanishing of all factors
give ordered convergence to the unconditional product. -/
theorem hasOrderedProduct_of_summable_norm (hu : Summable (fun n => ‖u n‖))
    (hne : ∀ n, 1 + u n ≠ 0) :
    HasOrderedProduct (fun n => 1 + u n) (∏' n, (1 + u n)) :=
  ⟨tprod_one_add_ne_zero hu hne, (multipliable_one_add_of_summable_norm hu).hasProd.tendsto_prod_nat⟩

/-- If the powers of order p+1 are absolutely summable, the difference
between each logarithm and its Taylor polynomial of degree p is summable. -/
theorem summable_log_sub_logTaylor_of_pow (hu : Summable (fun n => ‖u n‖ ^ (p+1))) :
    Summable (fun n => log (1 + u n) - logTaylor (p+1) (u n)) := by
  apply (hu.mul_right (2 / ((p:ℝ)+1))).of_norm_bounded_eventually_nat
  have hsmall : ∀ᶠ n in atTop, ‖u n‖ < 1 / 2 := by
    filter_upwards [hu.tendsto_atTop_zero.eventually (Iio_mem_nhds
      (show (0:ℝ) < (1/2:ℝ)^(p+1) by positivity))] with n hn
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h (p+1))) hn
  filter_upwards [hsmall] with n hn
  have hn' : ‖u n‖ < 1 := by linarith
  have hi : (1 - ‖u n‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hn') two_pos]
    linarith
  refine (norm_log_sub_logTaylor_le p hn').trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)

/-- Under power summability, convergence of a nonzero ordered product
is equivalent to ordinary convergence of the series of Taylor polynomials.
The sum of the absolutely convergent remainders supplies the correction. -/
theorem hasOrderedProduct_iff_tendsto_logTaylor (hu : Summable (fun n => ‖u n‖ ^ (p+1)))
    (hne : ∀ n, 1 + u n ≠ 0) (z : ℂ) :
    HasOrderedProduct (fun n => 1 + u n) z ↔
      ∃ w : ℂ, Tendsto (fun N => ∑ n ∈ range N, logTaylor (p+1) (u n)) atTop (𝓝 w) ∧
        exp (w + ∑' n, (log (1 + u n) - logTaylor (p+1) (u n))) = z := by
  have hr := (summable_log_sub_logTaylor_of_pow hu).hasSum.tendsto_sum_nat
  constructor
  · intro H
    obtain ⟨v,hv,he⟩ := H.exists_tendsto_log
    refine ⟨v - ∑' n, (log (1 + u n) - logTaylor (p+1) (u n)), ?_, by rw [sub_add_cancel, he]⟩
    simpa only [sum_sub_distrib, sub_sub_cancel] using hv.sub hr
  · rintro ⟨w,hw,he⟩
    rw [← he]
    apply hasOrderedProduct_of_tendsto_log hne
    simpa only [sum_sub_distrib, add_sub_cancel] using hw.add hr

/-- For square-summable increments and nonzero factors, the product converges
to a nonzero limit exactly when the series of increments converges in order. -/
theorem exists_hasOrderedProduct_iff_of_summable_sq (hu : Summable (fun n => ‖u n‖ ^ 2))
    (hne : ∀ n, 1 + u n ≠ 0) :
    (∃ z, HasOrderedProduct (fun n => 1 + u n) z) ↔
      ∃ w, Tendsto (fun N => ∑ n ∈ range N, u n) atTop (𝓝 w) := by
  have he (z : ℂ) : logTaylor (1+1) z = z := by
    simp [logTaylor_succ, logTaylor_zero]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw,_⟩ := (hasOrderedProduct_iff_tendsto_logTaylor (p := 1) hu hne z).mp hz
    exact ⟨w,by simpa only [he] using hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,(hasOrderedProduct_iff_tendsto_logTaylor (p := 1) hu hne _).mpr
      ⟨w,by simpa only [he] using hw,rfl⟩⟩

end AnalyticNumberTheory.AnalyticTools.Gamma
