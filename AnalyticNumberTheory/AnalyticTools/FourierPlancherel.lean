import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! # Fourier integrals on L¹ and L¹ ∩ L²

The pointwise transform is a bounded continuous function. To identify it
with the Hilbert-space transform, test both transforms against a compactly
supported smooth function and move the Fourier integral to the test function.
-/

noncomputable section
open MeasureTheory Filter FourierTransform SchwartzMap
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff
namespace AnalyticNumberTheory.AnalyticTools

/-- The Fourier integral of an integrable function is bounded by its
L¹ norm, continuously depends on frequency and tends to zero at both ends. -/
theorem fourier_integral_properties {f : ℝ → ℂ} (hf : Integrable f) :
    (∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖) ∧ Continuous (𝓕 f) ∧
      Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) := by
  refine ⟨Real.norm_fourier_le_integral_norm f,?_,Real.zero_at_infty_fourier f⟩
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- Moving a Fourier integral across an integral pairing, with no
complex conjugation, requires just two L¹ hypotheses. -/
theorem integral_fourier_mul_eq {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner hf hg

/-- On L¹ ∩ L² the pointwise Fourier integral represents the L² transform
almost everywhere. -/
theorem fourier_toLp_ae_eq {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (⇑(𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  have htest (g : 𝓢(ℝ, ℂ)) :
      (∫ x, g x * (𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ)) x) = ∫ x, g x * 𝓕 f x := by
    have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T g) (Lp.fourier_toTemperedDistribution_eq h₂.toLp)
    change 𝓕 (Lp.toTemperedDistribution h₂.toLp) g =
      Lp.toTemperedDistribution (𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ)) g at he
    rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply] at he
    simp only [smul_eq_mul] at he
    rw [← he,← integral_fourier_mul_eq g.integrable hf]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx,SchwartzMap.fourier_coe]
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num))
    (fourier_integral_properties hf).2.1.locallyIntegrable
  intro g hd hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa [Complex.real_smul] using htest (hc'.toSchwartzMap hd')

/-- The pointwise transform of an L¹ ∩ L² function is square integrable. -/
theorem memLp_fourier_two {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 h₂.toLp : Lp ℂ 2 (volume : Measure ℝ))).ae_eq (fourier_toLp_ae_eq hf h₂)

/-- Parseval's identity for Fourier integrals of complex functions.
The second factor is conjugated on each side. -/
theorem fourier_parseval {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    (∫ x, f x * conj (g x)) = ∫ ξ, 𝓕 f ξ * conj (𝓕 g ξ) := by
  calc
    _ = ⟪hg₂.toLp, hf₂.toLp⟫ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp,hg₂.coeFn_toLp] with x hfx hgx
      simp [hfx,hgx]
    _ = ⟪𝓕 hg₂.toLp, 𝓕 hf₂.toLp⟫ := (Lp.inner_fourier_eq _ _).symm
    _ = _ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourier_toLp_ae_eq hf hf₂,fourier_toLp_ae_eq hg hg₂] with x hfx hgx
      simp [hfx,hgx]

/-- Plancherel's formula for the ordinary Fourier integral, in the
normalization with phase −2πixξ. -/
theorem fourier_plancherel {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∫ x, ‖f x‖ ^ 2) = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] using
    fourier_parseval hf h₂ hf h₂

end AnalyticNumberTheory.AnalyticTools
