import AnalyticNumberTheory.AnalyticTools.Gamma.StripPhase

/-! # Complex logarithmic asymptotics in vertical strips -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The positive leading amplitude at nonzero height. -/
def gammaStripAmplitude (σ t : ℝ) : ℝ :=
  Real.sqrt (2*Real.pi) * Real.exp (-(Real.pi/2)*|t|) * |t|^(σ-1/2)

/-- The amplitude is positive for either sign of a nonzero height. -/
theorem gammaStripAmplitude_pos (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    0 < gammaStripAmplitude σ t := by
  have := abs_pos.mpr ht
  unfold gammaStripAmplitude
  positivity

/-- The elementary expression for the logarithmic amplitude. -/
theorem log_gammaStripAmplitude (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Real.log (gammaStripAmplitude σ t) =
      Real.log (2*Real.pi)/2 - Real.pi/2*|t| + (σ-1/2)*Real.log |t| := by
  have hp := abs_pos.mpr ht
  rw [gammaStripAmplitude, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_exp, Real.log_rpow hp]
  ring

/-- Absolute error of the logarithmic amplitude over the whole strip. -/
theorem abs_logGamma_re_sub_log_amplitude_le {a b σ t : ℝ} (hσ : σ ∈ Icc a b)
    (ht : 1 ≤ |t|) :
    |(logGamma ((σ:ℂ)+t*I)).re - Real.log (gammaStripAmplitude σ t)| ≤
      stirlingStripErrorConst a b / |t| := by
  have ht0 := abs_pos.mp (zero_lt_one.trans_le ht)
  obtain ⟨r,he,hr⟩ := norm_complex_gamma_strip_log_error_le hσ ht
  change ‖Gamma ((σ:ℂ)+t*I)‖ = gammaStripAmplitude σ t * Real.exp r at he
  rw [logGamma_re (add_mul_I_mem_slitPlane σ ht0), he,
    Real.log_mul (gammaStripAmplitude_pos σ ht0).ne' (Real.exp_pos _).ne',
    Real.log_exp, add_sub_cancel_left]
  exact hr

/-- The leading logarithm keeps the full continuous phase. -/
def logGammaStripMain (σ t : ℝ) : ℂ :=
  (Real.log (gammaStripAmplitude σ t) : ℂ) + gammaStripPhase σ t * I

/-- The sum of the explicit constants controlling modulus and phase. -/
def logGammaStripConst (a b : ℝ) : ℝ :=
  stirlingStripErrorConst a b + gammaStripPhaseConst a b

/-- The strip constant is strictly positive for any pair of real endpoints. -/
theorem logGammaStripConst_pos (a b : ℝ) : 0 < logGammaStripConst a b := by
  have := stirlingStripErrorConst_pos a b
  dsimp only [logGammaStripConst, gammaStripPhaseConst]
  positivity

/-- Complex Stirling asymptotics for the normalized logarithm, uniform on the
strip including negative real parts and with both signs of the height. -/
theorem norm_logGamma_sub_strip_main_le {a b σ t : ℝ} (hσ : σ ∈ Icc a b) (ht : 1 ≤ |t|) :
    ‖logGamma ((σ:ℂ)+t*I) - logGammaStripMain σ t‖ ≤ logGammaStripConst a b / |t| := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [logGammaStripConst, add_div]
  simpa [logGammaStripMain] using
    add_le_add (abs_logGamma_re_sub_log_amplitude_le hσ ht) (abs_logGamma_im_sub_phase_le hσ ht)

/-- Leading term in polar form for the complex Gamma function. -/
def gammaStripMain (σ t : ℝ) : ℂ :=
  (gammaStripAmplitude σ t : ℂ) * exp (gammaStripPhase σ t * I)

/-- The polar expression is the exponential of the leading logarithm. -/
theorem exp_logGammaStripMain (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    exp (logGammaStripMain σ t) = gammaStripMain σ t := by
  rw [logGammaStripMain, exp_add, ← ofReal_exp, Real.exp_log (gammaStripAmplitude_pos σ ht)]
  rfl

/-- The absolute value of the complex leading term equals its amplitude. -/
theorem norm_gammaStripMain (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖gammaStripMain σ t‖ = gammaStripAmplitude σ t := by
  rw [← exp_logGammaStripMain σ ht, norm_exp, logGammaStripMain]
  simp [Real.exp_log (gammaStripAmplitude_pos σ ht)]

end AnalyticNumberTheory.AnalyticTools.Gamma
