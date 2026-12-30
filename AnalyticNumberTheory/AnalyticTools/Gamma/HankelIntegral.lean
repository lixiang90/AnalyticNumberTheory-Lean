import AnalyticNumberTheory.AnalyticTools.Gamma.Hankel

/-! # Explicit negative-axis contour for the reciprocal Gamma function -/

noncomputable section
open Complex Set MeasureTheory
open scoped Real
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- Circular part of the Hankel contour for exp(z) z^(-s) dz. The lifted
argument travels from minus pi to pi, with the logarithm real on the
positive axis. -/
def reciprocalGammaArc (r : ℝ) (s : ℂ) : ℂ :=
  I * ∫ θ : ℝ in -π..π, exp ((1-s) * (Real.log r + θ*I)) *
    exp (exp (Real.log r + θ*I))

/-- The common radial integral on the two banks of the negative real cut. -/
def reciprocalGammaRay (r : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi r, exp (-(t:ℂ)) * (t:ℂ)^(-s)

/-- Rotating the lifted Mellin circle by half a turn introduces one
constant phase, common to the whole arc. -/
theorem hankelMellinArc_exp_neg_eq (r : ℝ) (s : ℂ) :
    hankelMellinArc (fun w => exp (-w)) (1-s) (Real.log r) =
      exp ((π:ℂ)*(1-s)*I) * reciprocalGammaArc r s := by
  let X : ℂ := Real.log r
  let F (θ : ℝ) := exp ((1-s)*(X + θ*I)) * exp (exp (X + θ*I))
  have ha : (∫ θ : ℝ in 0..2*π, F (θ-π)) = ∫ θ : ℝ in -π..π, F θ := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, show 2*π-π = π by ring]
  change I * (∫ θ : ℝ in 0..2*π, exp ((1-s)*(X + θ*I)) * exp (-exp (X + θ*I))) =
    exp ((π:ℂ)*(1-s)*I) * (I * ∫ θ : ℝ in -π..π, F θ)
  rw [← ha, mul_left_comm _ I]
  refine congrArg (fun u : ℂ => I*u) ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [F]
  rw [ofReal_sub, show X + ((θ:ℂ)-π)*I = X + θ*I - π*I by ring, exp_sub _ ((π:ℂ)*I),
    exp_pi_mul_I, div_neg, div_one, ← mul_assoc, ← exp_add ((π:ℂ)*(1-s)*I)]
  ring_nf

/-- Arc and ray form of the normalized integral for any positive radius.
The jump on the two rays is twice i times sin(pi s). -/
theorem reciprocalGammaHankel_eq_arc_add_ray {r : ℝ} (hr : 0 < r) (s : ℂ) :
    reciprocalGammaHankel (Real.log r) s =
      reciprocalGammaArc r s / (2*π*I) + sin (π*s) / (π:ℂ) * reciprocalGammaRay r s := by
  rw [reciprocalGammaHankel, mellinHankelIntegral, hankelMellinArc_exp_neg_eq,
    Real.exp_log hr, hankelMonodromy_eq_sine, show (1:ℂ)-s-1 = -s by ring,
    show (π:ℂ)*(1-s) = π - π*s by ring, sin_pi_sub, reciprocalGammaRay]
  field_simp [Complex.exp_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

/-- Hankel's integral for the reciprocal Gamma function with the circle
and both oriented rays written separately. The lower bank approaches the
origin and the upper bank returns to infinity. -/
theorem inv_gamma_eq_hankel_integral {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (Complex.Gamma s)⁻¹ =
      (exp (π*s*I) * reciprocalGammaRay r s + reciprocalGammaArc r s -
       exp (-(π*s)*I) * reciprocalGammaRay r s) / (2*π*I) := by
  rw [← reciprocalGammaHankel_eq_inv (Real.log r), reciprocalGammaHankel_eq_arc_add_ray hr,
    Complex.sin]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  ring_nf
  simp only [I_sq]
  ring

end AnalyticNumberTheory.AnalyticTools.Gamma
