import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmBranch
import Mathlib.Analysis.Complex.Convex

/-! # Uniqueness of a logarithm normalized at positive infinity -/

noncomputable section
open Complex Set Filter
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- A logarithm tending to zero on the positive real axis must agree with
the principal logarithm along the tail of that axis. -/
theorem eventually_eq_principal_log {f g : ℂ → ℂ}
    (he : ∀ᶠ x : ℝ in atTop, Complex.exp (g x) = f x)
    (hg : Tendsto (fun x : ℝ => g x) atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, g x = Complex.log (f x) := by
  have hi : Tendsto (fun x : ℝ => (g x).im) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp hg
  filter_upwards [he,hi.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with x hex hx
  rw [← hex,Complex.log_exp hx.1 hx.2.le]

/-- On a connected open domain containing a positive real ray, the
normalization at infinity determines the logarithm, even if continuity
alone was assumed of the competing branches. -/
theorem eqOn_logarithms_of_tendsto_zero {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hr : ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ U) {f g h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : ContinuousOn g U) (hh : ContinuousOn h U)
    (heg : ∀ z ∈ U, Complex.exp (g z) = f z) (heh : ∀ z ∈ U, Complex.exp (h z) = f z)
    (hgl : Tendsto (fun x : ℝ => g x) atTop (𝓝 0))
    (hhl : Tendsto (fun x : ℝ => h x) atTop (𝓝 0)) : U.EqOn g h := by
  have h₁ := eventually_eq_principal_log (f := f) (hr.mono fun x hx => heg x hx) hgl
  have h₂ := eventually_eq_principal_log (f := f) (hr.mono fun x hx => heh x hx) hhl
  obtain ⟨x,hx,h₁x,h₂x⟩ := (hr.and (h₁.and h₂)).exists
  exact eqOn_holomorphic_logarithms ho hc hf hg hh heg heh hx (h₁x.trans h₂x.symm)

/-- Uniqueness on a right half-plane with an extended real left endpoint.
For the whole plane one may restrict to an ordinary half-plane through
each point before using the normalization. -/
theorem eqOn_logarithms_halfPlane {σ : EReal} {f g h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | σ < z.re})
    (hg : ContinuousOn g {z : ℂ | σ < z.re}) (hh : ContinuousOn h {z : ℂ | σ < z.re})
    (heg : ∀ z : ℂ, σ < z.re → Complex.exp (g z) = f z)
    (heh : ∀ z : ℂ, σ < z.re → Complex.exp (h z) = f z)
    (hgl : Tendsto (fun x : ℝ => g x) atTop (𝓝 0))
    (hhl : Tendsto (fun x : ℝ => h x) atTop (𝓝 0)) :
    EqOn g h {z : ℂ | σ < z.re} := by
  intro z hz
  obtain ⟨r,hr,hrz⟩ := EReal.lt_iff_exists_real_btwn.mp (show σ < z.re from hz)
  have hs : {w : ℂ | r < w.re} ⊆ {w : ℂ | σ < w.re} :=
    fun w hw => hr.trans (EReal.coe_lt_coe_iff.mpr hw)
  have ht : ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ {w : ℂ | r < w.re} := eventually_gt_atTop r
  exact eqOn_logarithms_of_tendsto_zero (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt r).isPreconnected ht (hf.mono hs) (hg.mono hs) (hh.mono hs)
    (fun w hw => heg w (hs hw)) (fun w hw => heh w (hs hw)) hgl hhl
    (show z ∈ {w : ℂ | r < w.re} from EReal.coe_lt_coe_iff.mp hrz)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
