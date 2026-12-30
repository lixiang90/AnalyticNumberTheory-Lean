import AnalyticNumberTheory.DirichletSeries.FrequencyConvergence

/-! # Abel remainders and the half-plane of a summatory estimate -/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {s₀ z : ℂ} {C α : ℝ}

/-- Summatory growth gives ordered convergence at every displacement with
real part above the growth exponent. -/
theorem convergesAt_of_summatory_bound
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) : F.ConvergesAt a (s₀+z) :=
  ⟨_,F.tendsto_partialSum_integral a h hz⟩

/-- Value of the sum as a Laplace integral in frequency height. -/
theorem sum_eq_laplace_summatory
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) :
    F.sum a (s₀+z) =
      z * ∫ u : ℝ in Ioi (F 0), F.summatory a s₀ u * Complex.exp (-z*u) :=
  tendsto_nhds_unique (convergesAt_of_summatory_bound h hz).tendsto
    (F.tendsto_partialSum_integral a h hz)

/-- Exact remainder at a real cutoff, with the endpoint term separated from
the integral over the open tail. The summatory function includes the endpoint. -/
theorem sum_sub_summatory_eq_laplace_tail
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u))
    (hz : α < z.re) {v : ℝ} (hv : F 0 ≤ v) :
    F.sum a (s₀+z) - F.summatory a (s₀+z) v =
      z * (∫ u : ℝ in Ioi v, F.summatory a s₀ u * Complex.exp (-z*u)) -
        F.summatory a s₀ v * Complex.exp (-z*v) := by
  have he := intervalIntegral.integral_interval_add_Ioi
    (F.integrable_summatory_weight a h hz le_rfl) (F.integrable_summatory_weight a h hz hv)
  rw [sum_eq_laplace_summatory h hz, F.summatory_eq_boundary_add_integral,
    ← he,mul_add]
  abel

/-- The line supplied by the growth estimate is an upper bound on the
extended-real abscissa, without any sign restriction on the exponent. -/
theorem abscissa_le_of_summatory_bound
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u)) :
    F.abscissa a ≤ ((s₀.re+α:ℝ):EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun x hx => ?_
  have hx' := EReal.coe_lt_coe_iff.mp hx
  have hc : F.ConvergesAt a (x:ℂ) := by
    simpa only [add_sub_cancel] using convergesAt_of_summatory_bound h
      (z := (x:ℂ)-s₀) (by rw [sub_re,ofReal_re]; linarith)
  simpa using abscissa_le_re hc

/-- The sum is holomorphic throughout the half-plane certified by the bound. -/
theorem analyticOnNhd_sum_of_summatory_bound
    (h : ∀ u, F 0 ≤ u → ‖F.summatory a s₀ u‖ ≤ C * Real.exp (α*u)) :
    AnalyticOnNhd ℂ (F.sum a) {s : ℂ | s₀.re+α < s.re} :=
  (F.analyticOnNhd_sum a).mono fun _ hs =>
    lt_of_le_of_lt (abscissa_le_of_summatory_bound h) (EReal.coe_lt_coe_iff.mpr hs)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
