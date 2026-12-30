import AnalyticNumberTheory.AnalyticTools.Summation.IntegralTaylor

/-! # Decay of the integrand and its first derivative at infinity -/

noncomputable section
open Filter MeasureTheory Set Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem integral_step_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hc : Continuous f) {l : Filter ℝ} {L : E}
    (hF : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) l (𝓝 L))
    {d : ℝ} (hd : Tendsto (fun x => x+d) l l) :
    Tendsto (fun x => ∫ t in x..x+d, f t) l (𝓝 0) := by
  have h := (hF.comp hd).sub hF
  rw [sub_self] at h
  apply h.congr
  intro x
  change (∫ t in (0:ℝ)..x+d, f t) - (∫ t in (0:ℝ)..x, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (x+d)),add_sub_cancel_left]

private theorem decay_of_primitive_limits {f g h : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) {l : Filter ℝ} {L : ℂ} {H : ℝ}
    (hshift : ∀ d : ℝ, Tendsto (fun x => x+d) l l)
    (hF : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) l (𝓝 L))
    (hH : Tendsto (fun x => ∫ t in (0:ℝ)..x, ‖h t‖) l (𝓝 H)) :
    Tendsto f l (𝓝 0) ∧ Tendsto g l (𝓝 0) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hlin (d : ℝ) (hd : |d| ≤ 1) :
      Tendsto (fun x => (d:ℂ) * f x + (d:ℂ)^2 / 2 * g x) l (𝓝 0) := by
    have hr : Tendsto (fun x => integralTaylorRemainder h x (x+d)) l (𝓝 0) := by
      have hb := (integral_step_limit hc.norm hH (hshift d)).abs
      rw [abs_zero] at hb
      exact squeeze_zero_norm (fun x => norm_integralTaylorRemainder_le hi
        (by simpa only [add_sub_cancel_left] using hd)) hb
    have ht := (integral_step_limit hfc hF (hshift d)).sub hr
    rw [sub_zero] at ht
    apply ht.congr
    intro x
    rw [integral_taylor_linear hf hg hc,add_sub_cancel_right,ofReal_add,add_sub_cancel_left]
  have hp := hlin 1 (by simp)
  have hn := hlin (-1) (by simp)
  constructor
  · have ht := (hp.sub hn).div_const (2:ℂ)
    rw [sub_zero, zero_div] at ht
    apply ht.congr
    intro x
    push_cast
    ring
  · have ht := hp.add hn
    rw [add_zero] at ht
    apply ht.congr
    intro x
    push_cast
    ring

/-- On the right half-line, convergence of the improper integral of f
and absolute integrability of its second derivative force f and f' to
vanish at infinity. Complex-valued functions are allowed. -/
theorem tendsto_zero_of_improper_second_derivative_atTop {f g h : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) {R : ℂ}
    (hR : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) atTop (𝓝 R)) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) :=
  decay_of_primitive_limits hf hg hc hi
    (fun d => tendsto_atTop_add_const_right _ d tendsto_id) hR
    (intervalIntegral_tendsto_integral_Ioi _ hi.norm.integrableOn tendsto_id)

/-- The corresponding decay at negative infinity. The primitive of f
is only required to have a limit at the negative end. -/
theorem tendsto_zero_of_improper_second_derivative_atBot {f g h : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) {L : ℂ}
    (hL : Tendsto (fun x => ∫ t in x..0, f t) atBot (𝓝 L)) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Iic (0:ℝ) hi.norm.integrableOn tendsto_id
  have hf' : Tendsto (fun x => ∫ t in (0:ℝ)..x, f t) atBot (𝓝 (-L)) :=
    hL.neg.congr fun x => (intervalIntegral.integral_symm (f := f) x 0).symm
  have ht' : Tendsto (fun x => ∫ t in (0:ℝ)..x, ‖h t‖) atBot
      (𝓝 (-(∫ t in Iic (0:ℝ), ‖h t‖))) :=
    ht.neg.congr fun x => (intervalIntegral.integral_symm (f := fun t => ‖h t‖) x 0).symm
  exact decay_of_primitive_limits hf hg hc hi
    (fun d => tendsto_atBot_add_const_right _ d tendsto_id) hf' ht'

end AnalyticNumberTheory.AnalyticTools.Summation
