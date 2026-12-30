import AnalyticNumberTheory.AnalyticTools.AbsoluteFourierInversion
import AnalyticNumberTheory.AnalyticTools.MellinJordanInversion
import AnalyticNumberTheory.AnalyticTools.ComplexLaplaceInversion

/-! # A jump prevents absolute convergence of vertical inversion -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools

/-- A jump at any positive point precludes absolute integrability in
height of the Mellin transform, even on a line of absolute convergence. -/
theorem not_integrable_mellin_of_jump {f : ℝ → ℂ} {x σ : ℝ} {L R : ℂ}
    (hx : 0 < x) (hf : MellinConvergent f (σ:ℂ)) (hl : Tendsto f (𝓝[<] x) (𝓝 L))
    (hr : Tendsto f (𝓝[>] x) (𝓝 R)) (hne : L ≠ R) :
    ¬ Integrable (fun t : ℝ => mellin f ((σ:ℂ)+t*I)) := by
  intro hF
  obtain ⟨h₁,h₂⟩ := mellinLogPullback_tendsto_sides σ hx hl hr
  refine not_integrable_fourier_of_jump (integrable_mellinLogPullback hf) h₁ h₂ ?_ ?_
  · exact fun h => hne (smul_right_injective ℂ (Real.exp_pos _).ne' h.symm)
  · have hc : 0 < 2*Real.pi := by positivity
    exact (hF.comp_mul_left' hc.ne').congr (ae_of_all _ fun ξ =>
      (fourier_mellinLogPullback f σ ξ).symm)

private theorem laplace_obstruction {f : ℝ → ℂ} {x σ : ℝ} {L R : ℂ}
    (hf : Integrable (laplaceDamped σ f))
    (hl : Tendsto (laplaceDamped σ f) (𝓝[<] x) (𝓝 L))
    (hr : Tendsto (laplaceDamped σ f) (𝓝[>] x) (𝓝 R)) (hne : L ≠ R) :
    ¬ Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I)) := by
  intro hF
  have hc : 0 < 2*Real.pi := by positivity
  exact not_integrable_fourier_of_jump hf hl hr hne
    ((hF.comp_mul_left' hc.ne').congr (ae_of_all _ fun ξ => (fourier_laplaceDamped f σ ξ).symm))

/-- A jump in the interior of the positive half-line prevents absolute
integrability of the Laplace transform along any admissible line. -/
theorem not_integrable_laplace_of_jump {f : ℝ → ℂ} {x σ : ℝ} {L R : ℂ}
    (hx : 0 < x) (hf : Integrable (laplaceDamped σ f)) (hl : Tendsto f (𝓝[<] x) (𝓝 L))
    (hr : Tendsto f (𝓝[>] x) (𝓝 R)) (hne : L ≠ R) :
    ¬ Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I)) := by
  have h₁ := tendsto_laplaceDamped_of_pos (σ := σ) hl (tendsto_id.mono_left nhdsWithin_le_nhds)
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx))
  have h₂ := tendsto_laplaceDamped_of_pos (σ := σ) hr (tendsto_id.mono_left nhdsWithin_le_nhds)
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx))
  exact laplace_obstruction hf h₁ h₂ fun h => hne (mul_left_cancel₀ (Complex.exp_ne_zero _) h)

/-- A nonzero right limit at the origin is already an obstruction, since
the zero extension has left limit zero. -/
theorem not_integrable_laplace_of_right_limit_ne_zero {f : ℝ → ℂ} {σ : ℝ} {R : ℂ}
    (hf : Integrable (laplaceDamped σ f)) (hr : Tendsto f (𝓝[>] 0) (𝓝 R)) (hne : R ≠ 0) :
    ¬ Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I)) := by
  have hl : Tendsto (laplaceDamped σ f) (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < (0:ℝ))
    simp [laplaceDamped,ht.not_gt]
  have hr' := tendsto_laplaceDamped_of_pos (σ := σ) hr
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  exact laplace_obstruction hf hl hr' (mul_ne_zero (Complex.exp_ne_zero _) hne).symm

end AnalyticNumberTheory.AnalyticTools
