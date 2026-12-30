import AnalyticNumberTheory.DirichletSeries.FrequencyInvariance

/-! # Differentiating and integrating ordinary Dirichlet series -/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries
open DirichletFrequency

/-- Coefficients of the horizontal integral, with the term at one removed. -/
def divLog (a : ℕ → ℂ) (n : ℕ) : ℂ := a n / Complex.log n

/-- Coefficients of the k-th derivative of an ordinary Dirichlet series. -/
def logDerivativeCoeff (a : ℕ → ℂ) (k n : ℕ) : ℂ := (-Complex.log n)^k * a n

variable {a : ℕ → ℂ} {s : ℂ}

private theorem log_freq_cast (n : ℕ) :
    (logarithmic n : ℂ) = Complex.log ((n+1 : ℕ) : ℂ) := by
  change (Real.log ((n+1 : ℕ) : ℝ) : ℂ) = _
  rw [Complex.ofReal_log (by positivity),Complex.ofReal_natCast]

private theorem divLog_eq (a : ℕ → ℂ) :
    logarithmic.divFrequency (fun n => a (n+1)) = fun n => divLog a (n+1) := by
  funext n
  simp only [divFrequency,divLog,log_freq_cast]

private theorem logDerivativeCoeff_eq (a : ℕ → ℂ) (k : ℕ) :
    (fun n => (-(logarithmic n : ℂ))^k * a (n+1)) = fun n => logDerivativeCoeff a k (n+1) := by
  funext n
  simp only [logDerivativeCoeff,log_freq_cast]

/-- Dividing by the logarithm preserves ordered convergence at every point
of convergence of the given series with zero first coefficient. -/
theorem DirichletConvergesAt.div_log (hs : DirichletConvergesAt a s) (ha : a 1 = 0) :
    DirichletConvergesAt (divLog a) s := by
  have h := ((logarithmic_convergesAt a s).mpr hs).divFrequency (fun _ => ha)
  rwa [divLog_eq,logarithmic_convergesAt] at h

/-- The horizontal integral is absolutely integrable if the original series
converges in order at its initial point and its first coefficient vanishes. -/
theorem DirichletConvergesAt.integrableOn_ray (hs : DirichletConvergesAt a s) (ha : a 1 = 0) :
    IntegrableOn (fun t : ℝ => dirichletSum a (s+t)) (Ioi 0) := by
  simpa only [logarithmic_sum] using
    (((logarithmic_convergesAt a s).mpr hs).integrable_tendsto_integral_ray (fun _ => ha)).1

/-- Integration along the ray from s to the right divides the nth coefficient
by log n, even at an initial point of conditional convergence. -/
theorem DirichletConvergesAt.integral_ray (hs : DirichletConvergesAt a s) (ha : a 1 = 0) :
    (∫ t : ℝ in Ioi 0, dirichletSum a (s+t)) = dirichletSum (divLog a) s := by
  simpa only [divLog_eq,logarithmic_sum] using
    ((logarithmic_convergesAt a s).mpr hs).integral_ray (fun _ => ha)

/-- Convergence of the integrals over finite segments to the divided series. -/
theorem DirichletConvergesAt.tendsto_integral_ray (hs : DirichletConvergesAt a s) (ha : a 1 = 0) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0:ℝ)..T, dirichletSum a (s+t))
      atTop (𝓝 (dirichletSum (divLog a) s)) := by
  rw [← hs.integral_ray ha]
  exact intervalIntegral_tendsto_integral_Ioi 0 (hs.integrableOn_ray ha) tendsto_id

/-- Termwise integration in the whole open half-plane of ordered convergence. -/
theorem integral_ray_dirichletSum (hs : abscissaOfConvergence a < (s.re : EReal)) (ha : a 1 = 0) :
    (∫ t : ℝ in Ioi 0, dirichletSum a (s+t)) = dirichletSum (divLog a) s :=
  (dirichletConvergesAt_of_abscissaOfConvergence_lt_re hs).integral_ray ha

/-- Every derivative is obtained by termwise differentiation in the full
open half-plane of ordered convergence, even outside absolute convergence. -/
theorem iteratedDeriv_dirichletSum (hs : abscissaOfConvergence a < (s.re : EReal)) (k : ℕ) :
    iteratedDeriv k (dirichletSum a) s = dirichletSum (logDerivativeCoeff a k) s := by
  rw [← funext (logarithmic_sum a),iteratedDeriv_sum _ _ (by rwa [logarithmic_abscissa]) k,
    logDerivativeCoeff_eq,logarithmic_sum]

/-- Division by the logarithm preserves the ordered abscissa. -/
theorem abscissaOfConvergence_divLog (a : ℕ → ℂ) :
    abscissaOfConvergence (divLog a) = abscissaOfConvergence a := by
  simpa only [divLog_eq,logarithmic_abscissa] using
    logarithmic.abscissa_divFrequency (fun n => a (n+1))

/-- Division by the logarithm preserves the absolute abscissa. -/
theorem abscissaOfAbsConv_divLog (a : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (divLog a) = LSeries.abscissaOfAbsConv a := by
  simpa only [divLog_eq,logarithmic_absoluteAbscissa] using
    logarithmic.absoluteAbscissa_divFrequency (fun n => a (n+1))

/-- Multiplying by a power of the negative logarithm preserves the ordered abscissa. -/
theorem abscissaOfConvergence_logDerivativeCoeff (a : ℕ → ℂ) (k : ℕ) :
    abscissaOfConvergence (logDerivativeCoeff a k) = abscissaOfConvergence a := by
  simpa only [logDerivativeCoeff_eq,logarithmic_abscissa] using
    logarithmic.abscissa_frequencyPower (fun n => a (n+1)) k

/-- Multiplying by a power of the negative logarithm preserves the absolute abscissa. -/
theorem abscissaOfAbsConv_logDerivativeCoeff (a : ℕ → ℂ) (k : ℕ) :
    LSeries.abscissaOfAbsConv (logDerivativeCoeff a k) = LSeries.abscissaOfAbsConv a := by
  simpa only [logDerivativeCoeff_eq,logarithmic_absoluteAbscissa] using
    logarithmic.absoluteAbscissa_frequencyPower (fun n => a (n+1)) k

end AnalyticNumberTheory.DirichletSeries
