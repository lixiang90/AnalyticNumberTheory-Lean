import AnalyticNumberTheory.RiemannZeta.HardyCompletedZeta

/-! # The vertical amplitude of the normalized archimedean factor -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.RiemannZeta

/-- Exponentially normalized real archimedean factor. -/
def hardyGammaFactor (s : ℂ) : ℂ := hardyExponentialFactor s * Complex.Gammaℝ s

/-- Positive leading amplitude on the vertical line of real part σ. -/
def hardyGammaAmplitude (σ : ℝ) : ℝ :=
  Real.sqrt (2 * π) * π ^ (-σ / 2) * (1 / 2 : ℝ) ^ (σ / 2 - 1 / 2)

/-- The leading amplitude is positive at every real part. -/
theorem hardyGammaAmplitude_pos (σ : ℝ) : 0 < hardyGammaAmplitude σ := by
  unfold hardyGammaAmplitude
  positivity

/-- The normalized completion factors as normalized gamma times zeta in
the open right half-plane. -/
theorem hardyCompletedZeta_eq_gamma_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    hardyCompletedZeta s = hardyGammaFactor s * riemannZeta s := by
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [hardyCompletedZeta, hardyGammaFactor, riemannZeta_def_of_ne_zero hn, mul_assoc,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)]

private theorem norm_factor (σ t : ℝ) :
    ‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)‖ =
      (Real.exp (π * t / 4) * π ^ (-σ / 2)) *
        ‖Complex.Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ := by
  rw [hardyGammaFactor, norm_mul, norm_hardyExponentialFactor, Complex.Gammaℝ_def, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have he : ((σ : ℂ) + (t : ℂ) * I) / 2 =
      ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [he]
  simp [mul_assoc]

private theorem norm_main (σ t : ℝ) (ht : 0 ≤ t) :
    (Real.exp (π * t / 4) * π ^ (-σ / 2)) *
      (Real.sqrt (2 * π) * Real.exp (-(π / 2) * (t / 2)) * (t / 2) ^ (σ / 2 - 1 / 2)) =
      hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2) := by
  have h : Real.exp (π * t / 4) * Real.exp (-(π / 2) * (t / 2)) = 1 := by
    rw [← Real.exp_add, show π * t / 4 + -(π / 2) * (t / 2) = 0 by ring, Real.exp_zero]
  rw [show t / 2 = (1 / 2 : ℝ) * t by ring,
    Real.mul_rpow (x := 1 / 2) (y := t) (by norm_num) ht]
  unfold hardyGammaAmplitude
  rw [show (1 / 2 : ℝ) * t = t / 2 by ring]
  linear_combination (π ^ (-σ / 2) * Real.sqrt (2 * π) * (1 / 2 : ℝ) ^ (σ / 2 - 1 / 2) *
    t ^ (σ / 2 - 1 / 2)) * h

/-- Uniform relative Stirling estimate with error O(1/t) throughout any
fixed vertical strip. The power of t is (σ-1)/2 and the leading factor
retains its exact dependence on σ. -/
theorem norm_hardyGammaFactor_relative (l u : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {σ t : ℝ}, σ ∈ Icc l u → 2 ≤ t →
      |‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)‖ -
        hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2)| ≤
        (K / t) * (hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2)) := by
  let B := stirlingStripErrorConst (l / 2) (u / 2)
  have hB : 0 ≤ B := stirlingStripErrorConst_nonneg ..
  refine ⟨2 * (Real.exp B * B) + 1, by positivity, fun {σ t} hσ ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  have h := norm_complex_gamma_strip_asymptotic_explicit (σ₁ := l / 2) (σ₂ := u / 2)
    (σ := σ / 2) (t := t / 2) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    (by rw [abs_of_pos (by linarith : 0 < t / 2)]; linarith)
  rw [abs_of_pos (by linarith : 0 < t / 2)] at h
  let Q := Real.exp (π * t / 4) * π ^ (-σ / 2)
  let M := Real.sqrt (2 * π) * Real.exp (-(π / 2) * (t / 2)) * (t / 2) ^ (σ / 2 - 1 / 2)
  let G := Complex.Gamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  change |‖G‖ - M| ≤ (Real.exp B * B / (t / 2)) * M at h
  rw [norm_factor, ← norm_main σ t ht₀.le]
  change |Q * ‖G‖ - Q * M| ≤ ((2 * (Real.exp B * B) + 1) / t) * (Q * M)
  rw [← mul_sub, abs_mul, abs_of_nonneg hQ]
  apply (mul_le_mul_of_nonneg_left h hQ).trans
  calc
    _ = (2 * (Real.exp B * B) / t) * (Q * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ht₀.le)
      (mul_nonneg hQ (by dsimp [M]; positivity))

/-- In a fixed closed strip the normalized factor is uniformly bounded by a
constant times its vertical power, for all t≥2. -/
theorem norm_hardyGammaFactor_strip {l u : ℝ} (hlu : l ≤ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ t : ℝ}, σ ∈ Icc l u → 2 ≤ t →
      ‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * t ^ (σ / 2 - 1 / 2) := by
  obtain ⟨K, hK, H⟩ := norm_hardyGammaFactor_relative l u
  have hc : Continuous hardyGammaAmplitude := by unfold hardyGammaAmplitude; fun_prop (disch := positivity)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) hc.continuousOn
  refine ⟨(1 + K) * hardyGammaAmplitude x, mul_pos (by linarith) (hardyGammaAmplitude_pos _),
    fun {σ t} hσ ht => ?_⟩
  have hp := Real.rpow_nonneg (by linarith : 0 ≤ t) (σ / 2 - 1 / 2)
  have hA := hardyGammaAmplitude_pos σ
  have h := (abs_le.mp (H hσ ht)).2
  have hq := mul_le_mul_of_nonneg_right (div_le_self hK.le (show 1 ≤ t by linarith)) (mul_nonneg hA.le hp)
  apply (show ‖hardyGammaFactor ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (1 + K) * hardyGammaAmplitude σ * t ^ (σ / 2 - 1 / 2) by linarith only [h, hq]).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax hσ) (by linarith)) hp

end AnalyticNumberTheory.RiemannZeta
