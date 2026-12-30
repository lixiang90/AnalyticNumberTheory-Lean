import AnalyticNumberTheory.AnalyticTools.Gamma.EulerGaussKernel

/-! # An effective Euler–Gauss limit formula in the right half-plane -/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The pointwise difference of the two Mellin integrands is dominated
by a shifted real Gamma integrand divided by n. -/
theorem norm_eulerGauss_integrand_sub_le (s : ℂ) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ‖(Real.exp (-x) : ℂ) * (x:ℂ)^(s-1) -
      (eulerGaussKernel n x : ℂ) * (x:ℂ)^(s-1)‖ ≤
      Real.exp (-x) * x ^ (s.re + 2 - 1) / n := by
  obtain ⟨h₀,he⟩ := eulerGaussKernel_error hn hx
  rw [← sub_mul, ← ofReal_sub, norm_mul, Complex.norm_of_nonneg h₀,
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx.le _)).trans_eq ?_
  rw [show s.re + 2 - 1 = (2:ℕ) + (s.re - 1) by push_cast; ring, Real.rpow_add hx,
    Real.rpow_natCast]
  ring

/-- Effective Euler–Gauss approximation. The right hand side depends
only on the real part of s, with no restriction on its imaginary part. -/
theorem norm_Gamma_sub_GammaSeq_le {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    ‖Complex.Gamma s - GammaSeq s n‖ ≤ Real.Gamma (s.re + 2) / n := by
  have hp : 0 < s.re + 2 := by linarith
  rw [gamma_eq_integral hs, GammaSeq_eq_integral_kernel hs hn,
    ← integral_sub (Complex.GammaIntegral_convergent hs) (integrableOn_eulerGaussKernel_cpow hs n),
    Real.Gamma_eq_integral hp, ← integral_div]
  refine norm_integral_le_of_norm_le ((Real.GammaIntegral_convergent hp).div_const n) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ fun x hx => norm_eulerGauss_integrand_sub_le s hn hx

/-- The Euler–Gauss sequence converges uniformly on each full vertical line
in the open right half-plane. -/
theorem tendstoUniformlyOn_GammaSeq_vertical {σ : ℝ} (hσ : 0 < σ) :
    TendstoUniformlyOn (fun n s => GammaSeq s n) Complex.Gamma atTop {s : ℂ | s.re = σ} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => Real.Gamma (σ+2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (Iio_mem_nhds hε)] with n hn he
  intro s hs
  change s.re = σ at hs
  rw [dist_eq_norm]
  refine (norm_Gamma_sub_GammaSeq_le (s := s) (by rwa [hs]) hn).trans_lt ?_
  rw [hs]
  exact he

/-- Uniform convergence on an entire closed vertical strip with bounded
positive real part. Neither endpoint imposes a height cutoff. -/
theorem tendstoUniformlyOn_GammaSeq_strip {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn (fun n s => GammaSeq s n) Complex.Gamma atTop
      {s : ℂ | s.re ∈ Icc a b} := by
  have hc : ContinuousOn (fun t : ℝ => Real.Gamma (t+2)) (Icc a b) := by
    intro t ht
    have hp : 0 < t + 2 := by linarith [ht.1]
    have ht : ContinuousAt Real.Gamma (t+2) :=
      (Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    exact (ht.comp (f := fun x : ℝ => x+2) (by fun_prop : ContinuousAt (fun x : ℝ => x+2) t)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have ht : Tendsto (fun n : ℕ => M / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, ht.eventually (Iio_mem_nhds hε)] with n hn he
  intro s hs
  change s.re ∈ Icc a b at hs
  rw [dist_eq_norm]
  refine (norm_Gamma_sub_GammaSeq_le (ha.trans_le hs.1) hn).trans_lt ?_
  have hg : Real.Gamma (s.re+2) ≤ M := (le_abs_self _).trans (hM s.re hs)
  exact (div_le_div_of_nonneg_right hg (Nat.cast_nonneg n)).trans_lt he

end AnalyticNumberTheory.AnalyticTools.Gamma
