import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeLinesEquality

/-! # Equality in a radial power bound on an annulus -/

noncomputable section
open Complex Set Metric
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c u : ℂ} {r₁ r₂ P Q C α : ℝ}

/-- A single-valued holomorphic function attaining a radial power bound in the interior
is one Laurent monomial. Only a zero coefficient can leave the original slope undetermined. -/
theorem eq_zpow_of_annulus_contact (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂})
    (hb : ∀ z : ℂ, r₁ < ‖z-c‖ → ‖z-c‖ < r₂ →
      ‖f z‖ ≤ C * Real.exp (α * Real.log ‖z-c‖))
    (hu₁ : r₁ < ‖u-c‖) (hu₂ : ‖u-c‖ < r₂)
    (he : ‖f u‖ = C * Real.exp (α * Real.log ‖u-c‖)) :
    ∃ (A : ℂ) (n : ℤ), ‖A‖ = C ∧ (C ≠ 0 → α = (n:ℝ)) ∧
      ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ → f z = A * (z-c)^n := by
  have hr₂ := hr₁.trans hr₁₂
  let a := Real.log r₁
  let b := Real.log r₂
  let g := fun z : ℂ => f (c + exp z)
  have ho : MapsTo (fun z : ℂ => c + exp z) (verticalStripOpen a b)
      {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂} := by
    intro z hz
    simp only [mem_ofPred_eq, add_sub_cancel_left, norm_exp]
    exact ⟨by rw [← Real.exp_log hr₁]; exact Real.exp_lt_exp.mpr hz.1,
      by rw [← Real.exp_log hr₂]; exact Real.exp_lt_exp.mpr hz.2⟩
  have hcl : MapsTo (fun z : ℂ => c + exp z) (verticalStripClosed a b)
      {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂} := by
    intro z hz
    simp only [mem_ofPred_eq, add_sub_cancel_left, norm_exp]
    exact ⟨by rw [← Real.exp_log hr₁]; exact Real.exp_le_exp.mpr hz.1,
      by rw [← Real.exp_log hr₂]; exact Real.exp_le_exp.mpr hz.2⟩
  have hgc : ContinuousOn g (verticalStripClosed a b) :=
    hc.comp (continuous_const.add continuous_exp).continuousOn hcl
  have hgd : DifferentiableOn ℂ g (verticalStripOpen a b) :=
    hd.comp ((differentiable_const c).add differentiable_exp).differentiableOn ho
  have hgb : ∀ z ∈ verticalStripOpen a b, ‖g z‖ ≤ C * Real.exp (α*z.re) := by
    intro z hz
    simpa only [g, add_sub_cancel_left, norm_exp, Real.log_exp] using
      hb _ (ho hz).1 (ho hz).2
  have hu : log (u-c) ∈ verticalStripOpen a b := by
    rw [verticalStripOpen, mem_preimage, log_re]
    exact ⟨Real.log_lt_log hr₁ hu₁,Real.log_lt_log (hr₁.trans hu₁) hu₂⟩
  have hge : ‖g (log (u-c))‖ = C * Real.exp (α*(log (u-c)).re) := by
    simpa [g, exp_log (norm_pos_iff.mp (hr₁.trans hu₁)), log_re] using he
  have hp : g (log (u-c) + 2 * Real.pi * I) = g (log (u-c)) := by
    unfold g
    rw [exp_periodic _]
  obtain ⟨A,n,hA,hn,hg⟩ :=
    eq_zpow_exp_of_periodic_strip_contact (Real.log_lt_log hr₁ hr₁₂) hgc hgd hgb hu hge hp
  refine ⟨A,n,hA,hn,fun z hz₁ hz₂ => ?_⟩
  have hz : log (z-c) ∈ verticalStripClosed a b := by
    rw [verticalStripClosed, mem_preimage, log_re]
    exact ⟨Real.log_le_log hr₁ hz₁,Real.log_le_log (hr₁.trans_le hz₁) hz₂⟩
  simpa [g, exp_log (norm_pos_iff.mp (hr₁.trans_le hz₁))] using hg _ hz

/-- A contact point for the three-circles inequality identifies the exponent with
the logarithmic slope of the two positive boundary bounds. -/
theorem hadamard_three_circles_pointwise_eq (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hc : ContinuousOn f {w : ℂ | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₂})
    (hd : DifferentiableOn ℂ f {w : ℂ | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₂})
    (hP : 0 < P) (hQ : 0 < Q)
    (hl : ∀ w ∈ sphere c r₁, ‖f w‖ ≤ P) (hr : ∀ w ∈ sphere c r₂, ‖f w‖ ≤ Q)
    (hu₁ : r₁ < ‖u-c‖) (hu₂ : ‖u-c‖ < r₂)
    (he : ‖f u‖ = P ^ (1 - Real.log (‖u-c‖ / r₁) / Real.log (r₂/r₁)) *
      Q ^ (Real.log (‖u-c‖ / r₁) / Real.log (r₂/r₁))) :
    ∃ (A : ℂ) (n : ℤ), ‖A‖ = hadamardScale (Real.log r₁) (Real.log r₂) P Q ∧
      hadamardSlope (Real.log r₁) (Real.log r₂) P Q = (n:ℝ) ∧
      ∀ z : ℂ, r₁ ≤ ‖z-c‖ → ‖z-c‖ ≤ r₂ → f z = A * (z-c)^n := by
  rw [Real.log_div (hr₁.trans hu₁).ne' hr₁.ne', Real.log_div (hr₁.trans hr₁₂).ne' hr₁.ne',
    hadamard_interpolation_eq_exp hP hQ] at he
  have hb : ∀ z : ℂ, r₁ < ‖z-c‖ → ‖z-c‖ < r₂ →
      ‖f z‖ ≤ hadamardScale (Real.log r₁) (Real.log r₂) P Q *
        Real.exp (hadamardSlope (Real.log r₁) (Real.log r₂) P Q * Real.log ‖z-c‖) := by
    intro z hz₁ hz₂
    have h := hadamard_three_circles_pointwise hr₁ hr₁₂ hc hd hl hr hz₁.le hz₂.le
    rwa [Real.log_div (hr₁.trans hz₁).ne' hr₁.ne', Real.log_div (hr₁.trans hr₁₂).ne' hr₁.ne',
      hadamard_interpolation_eq_exp hP hQ] at h
  obtain ⟨A,n,hA,hn,hf⟩ := eq_zpow_of_annulus_contact hr₁ hr₁₂ hc hd hb hu₁ hu₂ he
  exact ⟨A,n,hA,hn (Real.exp_pos _).ne',hf⟩

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
