import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BorelCaratheodory
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof

/-! # Logarithmic derivatives along an inward ray of a half-plane -/

noncomputable section

open Complex Filter Set Asymptotics
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- A bounded holomorphic function on the right half-plane, continuous up to
the imaginary axis, is bounded throughout by any bound on that axis. -/
theorem norm_le_of_bounded_right_half_plane {f : ℂ → ℂ} {B M : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.re}) (hb : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ B)
    (hm : ∀ t : ℝ, ‖f ((t : ℂ)*I)‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.re) : ‖f z‖ ≤ M := by
  apply PhragmenLindelof.right_half_plane_of_bounded_on_real hf _ _ hm hz
  · refine ⟨0, by norm_num, 0, isBigO_iff.mpr ⟨B, ?_⟩⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun w hw => by simpa using hb w hw.le
  · refine ⟨B, ?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖f (x : ℂ)‖ ≤ B
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hb x (by simpa)

/-- If a bounded zero-free holomorphic function has modulus at least
M exp(−Ax) on an inward ray from the imaginary axis, its logarithmic derivative there
has norm at most 2A, uniformly down to arbitrarily small x > 0. -/
theorem norm_logDeriv_le_of_inward_modulus {f : ℂ → ℂ} {t M A : ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re}) (hne : ∀ z : ℂ, 0 < z.re → f z ≠ 0)
    (hb : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ M)
    (hl : ∀ x : ℝ, 0 < x → M ≤ Real.exp (A*x)*‖f ((x : ℂ)+(t : ℂ)*I)‖)
    {x : ℝ} (hx : 0 < x) :
    ‖logDeriv f ((x : ℂ)+(t : ℂ)*I)‖ ≤ 2*A := by
  let p : ℂ := (x : ℂ)+(t : ℂ)*I
  have hp : p.re = x := by simp [p]
  have hsub : Metric.ball p x ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := (Complex.abs_re_le_norm (z-p)).trans_lt hz
    rw [Complex.sub_re, hp, abs_lt] at h
    exact show 0 < z.re by linarith [h.1]
  have hc : 0 < ‖f p‖ := norm_pos_iff.mpr (hne p (hp ▸ hx))
  have hh := landau_logDeriv_center_le_of_ne_zero hx (hf.mono hsub) (fun w hw => hne w (hsub hw))
    (M := Real.exp (A*x)) (fun w hw => by
      rw [norm_div, div_le_iff₀ hc]
      exact (hb w (hsub hw)).trans (hl x hx))
  rw [Real.log_exp] at hh
  exact hh.trans_eq (by field_simp [hx.ne'])

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
