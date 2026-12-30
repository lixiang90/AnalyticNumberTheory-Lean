import AnalyticNumberTheory.DirichletSeries.EulerLogarithm
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmAtInfinity

/-! # The normalized analytic logarithm of a completely multiplicative series -/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.DirichletSeries

variable {f : ℕ → ℂ} {s : ℂ}

/-- On some right half-plane the Euler logarithm agrees with the principal
logarithm. The half-plane can be chosen independently of the imaginary part. -/
theorem IsCompletelyMultiplicative.exists_eulerLog_eq_log (hf : IsCompletelyMultiplicative f)
    (ha : LSeries.abscissaOfAbsConv f < ⊤) :
    ∃ r : ℝ, ∀ s : ℂ, r ≤ s.re → eulerLog f s = Complex.log (LSeries f s) := by
  obtain ⟨r,hr⟩ := exists_re_ge_norm_eulerLog_lt ha Real.pi_pos
  obtain ⟨u,hu,_⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  refine ⟨max r u,fun s hs => ?_⟩
  obtain ⟨hsr,hsu⟩ := max_le_iff.mp hs
  have hm := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (hr s hsr))
  have hc := LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := s)
    (hu.trans_le (EReal.coe_le_coe_iff.mpr hsu))
  rw [← hf.exp_eulerLog hc,Complex.log_exp hm.1 hm.2.le]

/-- The Euler series is the only continuous logarithm in the absolute
half-plane which tends to zero along the real axis. -/
theorem IsCompletelyMultiplicative.eulerLog_unique (hf : IsCompletelyMultiplicative f)
    {g : ℂ → ℂ} (hg : ContinuousOn g {z : ℂ | LSeries.abscissaOfAbsConv f < z.re})
    (he : ∀ z : ℂ, LSeries.abscissaOfAbsConv f < z.re → Complex.exp (g z) = LSeries f z)
    (ht : Tendsto (fun x : ℝ => g x) atTop (𝓝 0)) :
    EqOn g (eulerLog f) {z : ℂ | LSeries.abscissaOfAbsConv f < z.re} := by
  intro z hz
  have htop := (show LSeries.abscissaOfAbsConv f < z.re from hz).trans (EReal.coe_lt_top _)
  exact eqOn_logarithms_halfPlane (LSeries_analyticOnNhd f).differentiableOn hg
    (analyticOnNhd_eulerLog f).continuousOn he
    (fun _ h => hf.exp_eulerLog (LSeriesSummable_of_abscissaOfAbsConv_lt_re h))
    ht (tendsto_eulerLog_atTop htop) hz

/-- The logarithmic derivative is the derivative of the normalized branch,
without any slit-plane restriction on the value of the original series. -/
theorem IsCompletelyMultiplicative.hasDerivAt_eulerLog (hf : IsCompletelyMultiplicative f)
    (hs : LSeries.abscissaOfAbsConv f < s.re) :
    HasDerivAt (eulerLog f) (deriv (LSeries f) s / LSeries f s) s := by
  refine hasDerivAt_logarithm_of_eventually_exp_eq
    ((analyticOnNhd_eulerLog f) s hs).continuousAt
    ((LSeries_analyticOnNhd f) s hs).differentiableAt.hasDerivAt ?_
  have ho : IsOpen {z : ℂ | LSeries.abscissaOfAbsConv f < z.re} :=
    isOpen_lt continuous_const (continuous_coe_real_ereal.comp Complex.continuous_re)
  filter_upwards [ho.mem_nhds hs] with z hz
  exact hf.exp_eulerLog (LSeriesSummable_of_abscissaOfAbsConv_lt_re hz)

/-- The negative logarithmic derivative is the series weighted by von Mangoldt. -/
theorem IsCompletelyMultiplicative.mangoldtTwist_eq_neg_logDeriv
    (hf : IsCompletelyMultiplicative f) (hs : LSeries.abscissaOfAbsConv f < s.re) :
    LSeries (mangoldtTwist f) s = -deriv (LSeries f) s / LSeries f s :=
  (LSeries_mul_vonMangoldt_eq_neg_logDeriv hf.toMonoidWithZeroHom hs).2

/-- Integrating the negative logarithmic derivative to the right gives the
normalized logarithm. Absolute integrability on this horizontal ray is part of the result. -/
theorem IsCompletelyMultiplicative.integral_neg_logDeriv (hf : IsCompletelyMultiplicative f)
    (hs : LSeries.abscissaOfAbsConv f < s.re) :
    IntegrableOn (fun t : ℝ => -deriv (LSeries f) (s+t) / LSeries f (s+t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, -deriv (LSeries f) (s+t) / LSeries f (s+t)) = eulerLog f s := by
  have h₁ : mangoldtTwist f 1 = 0 := by simp [mangoldtTwist]
  have hc : DirichletConvergesAt (mangoldtTwist f) s :=
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_mangoldtTwist_le f).trans_lt hs)).dirichletConvergesAt
  have he : EqOn (fun t : ℝ => dirichletSum (mangoldtTwist f) (s+t))
      (fun t : ℝ => -deriv (LSeries f) (s+t) / LSeries f (s+t)) (Ioi 0) := by
    intro t ht
    have ht' : LSeries.abscissaOfAbsConv f < (s+t).re :=
      hs.trans (EReal.coe_lt_coe_iff.mpr (by simpa using (show 0 < t from ht)))
    exact (LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_mangoldtTwist_le f).trans_lt ht')).dirichletSum_eq_LSeries.trans
        (hf.mangoldtTwist_eq_neg_logDeriv ht')
  refine ⟨(hc.integrableOn_ray h₁).congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,hc.integral_ray h₁]
  exact (summable_eulerLog (LSeriesSummable_of_abscissaOfAbsConv_lt_re hs)).dirichletSum_eq_LSeries

end AnalyticNumberTheory.DirichletSeries
