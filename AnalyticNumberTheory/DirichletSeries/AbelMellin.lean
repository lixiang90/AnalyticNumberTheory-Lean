import AnalyticNumberTheory.DirichletSeries.OrdinaryAbel
import AnalyticNumberTheory.DirichletSeries.FrequencyRemainder

/-! # Mellin representation and real-cutoff error for ordinary Dirichlet series -/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries
open DirichletFrequency

variable {a : ℕ → ℂ} {s₀ z : ℂ} {C α : ℝ}

/-- A power bound for ordinary partial sums is an exponential bound at
logarithmic frequencies, including when the exponent is negative. -/
theorem logarithmic_summatory_bound
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (u : ℝ) (hu : logarithmic 0 ≤ u) :
    ‖logarithmic.summatory (fun n => a (n+1)) s₀ u‖ ≤ C * Real.exp (α*u) := by
  have hu' : 0 ≤ u := by simpa [logarithmic] using hu
  have hh := logarithmic_summatory_log a s₀ (Real.exp_pos u)
  rw [Real.log_exp] at hh
  rw [hh,mul_comm α,Real.exp_mul]
  exact h _ (Real.one_le_exp_iff.mpr hu')

private theorem mellin_change (a : ℕ → ℂ) (s₀ z : ℂ) {x : ℝ} (hx : 0 < x) :
    x⁻¹ • (logarithmic.summatory (fun n => a (n+1)) s₀ (Real.log x) *
      Complex.exp (-z * (Real.log x:ℂ))) =
      dirichletPartialSum a s₀ ⌊x⌋₊ * (x:ℂ)^(-z-1) := by
  have he : Complex.exp (-z * (Real.log x:ℂ)) = (x:ℂ)^(-z) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, mul_comm]
  rw [logarithmic_summatory_log a s₀ hx, he, Complex.real_smul, ofReal_inv,
    Complex.cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one, div_eq_mul_inv]
  ring

/-- Logarithmic substitution converts the Laplace integral over a frequency
tail into the Mellin integral over the corresponding ordinary tail. -/
theorem integral_logarithmic_summatory_eq_mellin (a : ℕ → ℂ) (s₀ z : ℂ)
    {x : ℝ} (hx : 0 < x) :
    (∫ u : ℝ in Ioi (Real.log x), logarithmic.summatory (fun n => a (n+1)) s₀ u *
      Complex.exp (-z*u)) =
    ∫ y : ℝ in Ioi x, dirichletPartialSum a s₀ ⌊y⌋₊ * (y:ℂ)^(-z-1) := by
  rw [← integral_comp_log_Ioi _ hx]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hy => mellin_change a s₀ z (hx.trans hy))

/-- The Abel integral written in the ordinary variable is absolutely convergent
on every tail in the open half-plane of the power bound. -/
theorem integrableOn_dirichletPartialSum_mellin
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (hz : α < z.re) {y : ℝ} (hy : 1 ≤ y) :
    IntegrableOn (fun x : ℝ => dirichletPartialSum a s₀ ⌊x⌋₊ * (x:ℂ)^(-z-1)) (Ioi y) := by
  have h₀ : logarithmic 0 ≤ Real.log y := by simpa [logarithmic] using Real.log_nonneg hy
  have hi := logarithmic.integrable_summatory_weight _ (logarithmic_summatory_bound h) hz h₀
  have hy' := zero_lt_one.trans_le hy
  exact ((integrableOn_comp_log_Ioi _ hy').mpr hi).congr_fun
    (fun x hx => mellin_change a s₀ z (hy'.trans hx)) measurableSet_Ioi

/-- The ordered partial sums converge to the Mellin integral of the partial sums
taken at an arbitrary base point. -/
theorem tendsto_dirichletPartialSum_mellin
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (hz : α < z.re) :
    Tendsto (dirichletPartialSum a (s₀+z)) atTop
      (𝓝 (z * ∫ x : ℝ in Ioi 1, dirichletPartialSum a s₀ ⌊x⌋₊ * (x:ℂ)^(-z-1))) := by
  have ht := logarithmic.tendsto_partialSum_integral _ (logarithmic_summatory_bound h) hz
  rw [funext (logarithmic_partialSum a (s₀+z)),
    show logarithmic 0 = Real.log 1 by simp [logarithmic],
    integral_logarithmic_summatory_eq_mellin a s₀ z zero_lt_one] at ht
  exact ht

/-- Mellin representation of the ordinary sum under a power bound at s₀. -/
theorem dirichletSum_eq_mellin_partialSum
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (hz : α < z.re) :
    dirichletSum a (s₀+z) =
      z * ∫ x : ℝ in Ioi 1, dirichletPartialSum a s₀ ⌊x⌋₊ * (x:ℂ)^(-z-1) := by
  have ht := tendsto_dirichletPartialSum_mellin h hz
  exact tendsto_nhds_unique (DirichletConvergesAt.tendsto ⟨_,ht⟩) ht

/-- Real-cutoff remainder estimate in the ordinary variable, retaining the
dependence on the distance to the bounding line. -/
theorem norm_dirichletPartialSum_sub_sum_le_of_power_bound
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (hz : α < z.re) {x : ℝ} (hx : 1 ≤ x) :
    ‖dirichletPartialSum a (s₀+z) ⌊x⌋₊ - dirichletSum a (s₀+z)‖ ≤
      C * (1 + ‖z‖/(z.re-α)) * x^(α-z.re) := by
  have hx' := zero_lt_one.trans_le hx
  have ht : logarithmic 0 ≤ Real.log x := by simpa [logarithmic] using Real.log_nonneg hx
  have he := logarithmic.norm_summatory_sub_sum_le _ (logarithmic_summatory_bound h) hz ht
  rw [logarithmic_summatory_log a _ hx',logarithmic_sum a,
    neg_sub, mul_comm (α-z.re), Real.exp_mul, Real.exp_log hx'] at he
  exact he

/-- Exact ordinary remainder as a tail integral minus its lower boundary term.
The cutoff x may lie between two consecutive integers. -/
theorem dirichletSum_sub_partialSum_eq_mellin_tail
    (h : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ C * x^α)
    (hz : α < z.re) {x : ℝ} (hx : 1 ≤ x) :
    dirichletSum a (s₀+z) - dirichletPartialSum a (s₀+z) ⌊x⌋₊ =
      z * (∫ y : ℝ in Ioi x, dirichletPartialSum a s₀ ⌊y⌋₊ * (y:ℂ)^(-z-1)) -
        dirichletPartialSum a s₀ ⌊x⌋₊ * (x:ℂ)^(-z) := by
  have hx' := zero_lt_one.trans_le hx
  have ht : logarithmic 0 ≤ Real.log x := by simpa [logarithmic] using Real.log_nonneg hx
  have he := sum_sub_summatory_eq_laplace_tail (logarithmic_summatory_bound h) hz ht
  rw [logarithmic_sum a,logarithmic_summatory_log a _ hx',
    integral_logarithmic_summatory_eq_mellin a s₀ z hx',logarithmic_summatory_log a _ hx',
    ofReal_log hx'.le,mul_comm (-z),
    ← Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx'.ne')] at he
  exact he

/-- The usual Mellin integral in terms of unweighted coefficient sums. -/
theorem dirichletSum_eq_mellin_coeffPartialSum
    (h : ∀ x : ℝ, 1 ≤ x → ‖coeffPartialSum a ⌊x⌋₊‖ ≤ C * x^α)
    (hz : α < z.re) :
    dirichletSum a z = z * ∫ x : ℝ in Ioi 1, coeffPartialSum a ⌊x⌋₊ * (x:ℂ)^(-z-1) := by
  simp only [coeffPartialSum_eq_dirichletPartialSum_zero] at h ⊢
  simpa only [zero_add] using dirichletSum_eq_mellin_partialSum h hz

/-- Convergence at one point suffices for the Mellin identity strictly to its right. -/
theorem DirichletConvergesAt.sum_eq_mellin_right (h : DirichletConvergesAt a s₀)
    {s : ℂ} (hs : s₀.re < s.re) :
    dirichletSum a s =
      (s-s₀) * ∫ x : ℝ in Ioi 1, dirichletPartialSum a s₀ ⌊x⌋₊ * (x:ℂ)^(-(s-s₀)-1) := by
  obtain ⟨B,_,hB⟩ := h.exists_bound
  have hu : ∀ x : ℝ, 1 ≤ x → ‖dirichletPartialSum a s₀ ⌊x⌋₊‖ ≤ B * x^(0:ℝ) :=
    fun x _ => by simpa using hB ⌊x⌋₊
  simpa only [add_sub_cancel] using
    dirichletSum_eq_mellin_partialSum hu (z := s-s₀) (by simpa using sub_pos.mpr hs)

end AnalyticNumberTheory.DirichletSeries
