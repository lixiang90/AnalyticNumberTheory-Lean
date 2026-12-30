import AnalyticNumberTheory.AnalyticTools.Summation.FourierSecondDerivative

/-! # Fourier transformation with a conditionally convergent integral at zero -/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A twice continuously differentiable integrand, with integrable second
derivative h and separately converging improper integrals at the two ends.
The functions f and g need not be absolutely integrable. -/
structure ImproperFourierHypotheses (f g h : ℝ → ℂ) (L R : ℂ) : Prop where
  /-- The first derivative is g. -/
  first : ∀ t, HasDerivAt f (g t) t
  /-- The second derivative is h. -/
  second : ∀ t, HasDerivAt g (h t) t
  /-- Continuity of the second derivative. -/
  continuous : Continuous h
  /-- Absolute integrability of the second derivative. -/
  integrable : Integrable h
  /-- The improper integral to the left of zero. -/
  left : Tendsto (fun x => ∫ t in x..0, f t) atBot (𝓝 L)
  /-- The improper integral to the right of zero. -/
  right : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) atTop (𝓝 R)

/-- The zero-frequency integral and the transform of the second derivative
determine the full improper Fourier transform. -/
def secondDerivativeTransform (mass : ℂ) (h : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (if ξ = 0 then mass else 0) + 𝓕 h ξ / fourierMultiplier ξ ^ 2

@[simp] theorem secondDerivativeTransform_zero (mass : ℂ) (h : ℝ → ℂ) :
    secondDerivativeTransform mass h 0 = mass := by
  simp [secondDerivativeTransform,fourierMultiplier]

theorem secondDerivativeTransform_of_ne_zero (mass : ℂ) (h : ℝ → ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    secondDerivativeTransform mass h ξ = 𝓕 h ξ / fourierMultiplier ξ ^ 2 := by
  simp [secondDerivativeTransform,hξ]

variable {f g h : ℝ → ℂ} {L R : ℂ} {ι : Type*} {l : Filter ι} {a b : ι → ℝ}

/-- The two one-sided improper integrals control truncations whose endpoints
go to infinity independently. -/
theorem tendsto_improper_integral (H : ImproperFourierHypotheses f g h L R)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∫ t in a i..b i, f t) l (𝓝 (L+R)) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (H.first t).continuousAt
  exact ((H.left.comp ha).add (H.right.comp hb)).congr fun i =>
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (a i) 0)
      (hc.intervalIntegrable 0 (b i))

private theorem wave_boundary {F : ℝ → ℂ}
    (hL : Tendsto F atBot (𝓝 0)) (hR : Tendsto F atTop (𝓝 0))
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) (ξ : ℝ) :
    Tendsto (fun i => fourierWave ξ (b i) * F (b i) - fourierWave ξ (a i) * F (a i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => fourierWave ξ (b i) * F (b i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using (tendsto_zero_iff_norm_tendsto_zero.mp (hR.comp hb))
  have hv : Tendsto (fun i => fourierWave ξ (a i) * F (a i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using (tendsto_zero_iff_norm_tendsto_zero.mp (hL.comp ha))
  simpa only [sub_zero] using hu.sub hv

/-- The Fourier integral exists at every real frequency, with ordinary
two-sided improper convergence. At nonzero frequencies two integrations
by parts give the transform of h divided by the squared multiplier. -/
theorem tendsto_improper_fourier [l.IsCountablyGenerated]
    (H : ImproperFourierHypotheses f g h L R)
    (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) (ξ : ℝ) :
    Tendsto (fun i => ∫ t in a i..b i, fourierWave ξ t * f t)
      l (𝓝 (secondDerivativeTransform (L+R) h ξ)) := by
  by_cases hξ : ξ = 0
  · subst ξ
    rw [secondDerivativeTransform_zero]
    simpa [fourierWave,fourierMultiplier] using tendsto_improper_integral H ha hb
  obtain ⟨hfl,hgl⟩ :=
    tendsto_zero_of_improper_second_derivative_atBot H.first H.second H.continuous H.integrable H.left
  obtain ⟨hfr,hgr⟩ :=
    tendsto_zero_of_improper_second_derivative_atTop H.first H.second H.continuous H.integrable H.right
  have hI := intervalIntegral_tendsto_integral (integrable_fourierWave_mul H.integrable ξ) ha hb
  rw [integral_fourierWave_mul] at hI
  have hh := ((hI.sub (wave_boundary hgl hgr ha hb ξ)).sub
    ((wave_boundary hfl hfr ha hb ξ).const_mul (fourierMultiplier ξ))).div_const (fourierMultiplier ξ ^ 2)
  rw [sub_zero,mul_zero,sub_zero] at hh
  rw [secondDerivativeTransform_of_ne_zero _ _ hξ]
  exact hh.congr fun i => (integral_fourierWave_twice H.first H.second H.continuous hξ (a i) (b i)).symm

/-- If the original function is integrable, the improper transform agrees
with the usual Fourier transform. -/
theorem secondDerivativeTransform_eq_fourier (H : ImproperFourierHypotheses f g h L R)
    (hi : Integrable f) (ξ : ℝ) :
    secondDerivativeTransform (L+R) h ξ = 𝓕 f ξ := by
  have h₁ := tendsto_improper_fourier H tendsto_neg_atTop_atBot tendsto_id ξ
  have h₂ := intervalIntegral_tendsto_integral (integrable_fourierWave_mul hi ξ)
    tendsto_neg_atTop_atBot tendsto_id
  rw [integral_fourierWave_mul] at h₂
  exact tendsto_nhds_unique h₁ h₂

end AnalyticNumberTheory.AnalyticTools.Summation
