import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.JensenCounts

/-! # Normalizing Jensen's formula by the value at the center -/

noncomputable section
open MeasureTheory Set Metric MeromorphicOn Complex
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Multiplication by a nonzero constant leaves every weighted order count unchanged. -/
theorem weightedDivisorCount_const_smul (w : ℤ → ℝ) (f : ℂ → ℂ) (c : ℂ) (r : ℝ)
    {a : ℂ} (ha : a ≠ 0) :
    weightedDivisorCount w (a • f) c r = weightedDivisorCount w f c r := by
  unfold weightedDivisorCount
  rw [divisor_const_smul ha]

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- Jensen's formula as a logarithmic sum for the ratio f(z)/f(c). This identity
also covers circles passing through zeros or poles of f. -/
theorem jensen_formula_ratio (hR : 0 < R) (hf : MeromorphicOn f (closedBall c R))
    (ha : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z / f c‖) c R =
      ∑ᶠ z, (divisor f (closedBall c R) z : ℝ) * Real.log (R/‖c-z‖) := by
  let g := (f c)⁻¹ • f
  have hg : AnalyticAt ℂ g c := ha.const_smul
  have hgc : g c = 1 := by simp [g, hc]
  have hgc' : g c ≠ 0 := hgc.symm ▸ one_ne_zero
  have he : (fun z => Real.log ‖f z / f c‖) = fun z => Real.log ‖g z‖ := by
    funext z
    simp only [g, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hd : divisor g (closedBall c R) c = 0 := by
    rw [(hf.const_smul _).divisor_apply (mem_closedBall_self hR.le),
      hg.meromorphicOrderAt_eq, hg.analyticOrderAt_eq_zero.mpr hgc']
    simp
  rw [he, jensen_formula_meromorphic hR (show MeromorphicOn g _ from hf.const_smul _),
    hd, hg.meromorphicTrailingCoeffAt_of_ne_zero hgc', hgc]
  simp [g, divisor_const_smul (inv_ne_zero hc)]

/-- The normalized mean is the integral of the signed running count.
No logarithm is split across a potential zero on the circle. -/
theorem jensen_formula_ratio_radial (hR : 0 < R) (hf : MeromorphicOn f (closedBall c R))
    (ha : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z / f c‖) c R =
      ∫ t in Ioc (0:ℝ) R, ((zeroCount f c t : ℝ) - poleCount f c t)/t := by
  have he := (weightedDivisorCount_integral (w := fun n => (n:ℝ)) (by simp) hf hR.le).2
  rw [weightedDivisorCount_zero (by simp) ha.meromorphicAt, ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_zero.mpr hc] at he
  rw [jensen_formula_ratio hR hf ha hc]
  simp_rw [zeroCount_sub_poleCount]
  simpa using he.symm

/-- The angular integral and the radial integral coincide for an arbitrary center. -/
theorem jensen_angular_eq_radial (hR : 0 < R) (hf : MeromorphicOn f (closedBall c R))
    (ha : AnalyticAt ℂ f c) (hc : f c ≠ 0) :
    (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..(2*Real.pi),
      Real.log ‖f (c + R * exp (θ*I)) / f c‖) =
      ∫ t in (0:ℝ)..R, ((zeroCount f c t : ℝ) - poleCount f c t)/t := by
  rw [intervalIntegral.integral_of_le hR.le, ← jensen_formula_ratio_radial hR hf ha hc,
    Real.circleAverage_def, smul_eq_mul]
  rfl

/-- When there are no poles, the normalized logarithmic mean equals the integral
of the nonnegative zero count. -/
theorem jensen_formula_ratio_analytic (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z / f c‖) c R =
      ∫ t in Ioc (0:ℝ) R, (zeroCount f c t : ℝ)/t := by
  rw [jensen_formula_ratio_radial hR hf.meromorphicOn (hf c (mem_closedBall_self hR.le)) hc]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  simp [poleCount_eq_zero_of_analytic (hf.mono (closedBall_subset_closedBall ht.2))]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
