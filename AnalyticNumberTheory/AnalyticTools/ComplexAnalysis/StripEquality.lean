import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HadamardThreeCircles

/-! # Equality for exponential majorants on vertical strips -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The open strip is the linear preimage of a real interval. -/
theorem convex_verticalStripOpen (a b : ℝ) : Convex ℝ (verticalStripOpen a b) :=
  (convex_Ioo a b).linear_preimage reLm

/-- If a holomorphic function touches an exponential majorant at one interior point,
the quotient is constant on the entire closed strip. The slope may be any real number. -/
theorem eq_exp_of_strip_contact {f : ℂ → ℂ} {a b C α : ℝ} {u : ℂ} (hab : a < b)
    (hc : ContinuousOn f (verticalStripClosed a b))
    (hd : DifferentiableOn ℂ f (verticalStripOpen a b))
    (hb : ∀ z ∈ verticalStripOpen a b, ‖f z‖ ≤ C * Real.exp (α*z.re))
    (hu : u ∈ verticalStripOpen a b) (he : ‖f u‖ = C * Real.exp (α*u.re)) :
    ∃ A : ℂ, ‖A‖ = C ∧ ∀ z ∈ verticalStripClosed a b, f z = A * exp (α*z) := by
  let g := fun z : ℂ => f z / exp (α*z)
  have hx : Differentiable ℂ (fun z : ℂ => exp (α*z)) :=
    (differentiable_id.const_mul _).cexp
  have hg : DiffContOnCl ℂ g (verticalStripOpen a b) := by
    refine ⟨hd.div hx.differentiableOn (fun _ _ => exp_ne_zero _), ?_⟩
    rw [closure_verticalStripOpen hab]
    exact hc.div hx.continuous.continuousOn (fun _ _ => exp_ne_zero _)
  have hn (z : ℂ) : ‖g z‖ = ‖f z‖ / Real.exp (α*z.re) := by
    simp [g, norm_exp, mul_re]
  have hm : ‖g u‖ = C := by
    rw [hn, he, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have hmax : IsMaxOn (norm ∘ g) (verticalStripOpen a b) u := by
    intro z hz
    change ‖g z‖ ≤ ‖g u‖
    rw [hm, hn, div_le_iff₀ (Real.exp_pos _)]
    exact hb z hz
  have hconst := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_verticalStripOpen a b).isPreconnected (isOpen_verticalStripOpen a b) hg hu hmax
  rw [closure_verticalStripOpen hab] at hconst
  exact ⟨g u,hm,fun _ hz => (div_eq_iff (exp_ne_zero _)).mp (hconst hz)⟩

/-- A nonzero exponential on the strip can have period 2πi only for integral slope.
The period relation at a single pair of points suffices. -/
theorem integer_slope_of_exp_period {A u : ℂ} {α : ℝ} (hA : A ≠ 0)
    (h : A * exp (α*(u+2*Real.pi*I)) = A * exp (α*u)) :
    ∃ n : ℤ, α = (n:ℝ) := by
  have he := mul_left_cancel₀ hA h
  rw [mul_add, exp_add] at he
  have hper : exp (α*(2*Real.pi*I)) = 1 :=
    mul_left_cancel₀ (exp_ne_zero _) (he.trans (mul_one _).symm)
  obtain ⟨n,hn⟩ := exp_eq_one_iff.mp hper
  have hπ : (2*Real.pi*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  refine ⟨n,ofReal_injective ?_⟩
  rw [ofReal_intCast]
  exact mul_right_cancel₀ hπ hn

/-- Contact with an exponential majorant and vertical periodicity force
a single Fourier mode. Its exponent is determined when the function is nonzero. -/
theorem eq_zpow_exp_of_periodic_strip_contact {f : ℂ → ℂ} {a b C α : ℝ} {u : ℂ} (hab : a < b)
    (hc : ContinuousOn f (verticalStripClosed a b))
    (hd : DifferentiableOn ℂ f (verticalStripOpen a b))
    (hb : ∀ z ∈ verticalStripOpen a b, ‖f z‖ ≤ C * Real.exp (α*z.re))
    (hu : u ∈ verticalStripOpen a b) (he : ‖f u‖ = C * Real.exp (α*u.re))
    (hp : f (u+2*Real.pi*I) = f u) :
    ∃ (A : ℂ) (n : ℤ), ‖A‖ = C ∧ (C ≠ 0 → α = (n:ℝ)) ∧
      ∀ z ∈ verticalStripClosed a b, f z = A * (exp z)^n := by
  obtain ⟨A,hA,hf⟩ := eq_exp_of_strip_contact hab hc hd hb hu he
  by_cases hC : C = 0
  · have hA0 : A = 0 := norm_eq_zero.mp (hA.trans hC)
    refine ⟨A,0,hA,fun h => (h hC).elim,fun z hz => ?_⟩
    simp [hf _ hz, hA0]
  have hm := verticalStripOpen_subset_closed a b hu
  have hm' : u+2*Real.pi*I ∈ verticalStripClosed a b := by
    simpa [verticalStripClosed, mul_re, mul_im] using hm
  rw [hf _ hm', hf _ hm] at hp
  obtain ⟨n,hn⟩ := integer_slope_of_exp_period (fun e => hC (hA.symm.trans (norm_eq_zero.mpr e))) hp
  refine ⟨A,n,hA,fun _ => hn,fun z hz => ?_⟩
  rw [hf _ hz, hn, ofReal_intCast, exp_int_mul]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
