import AnalyticNumberTheory.DirichletSeries.UnitDifferenceBounds
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalBoundaryShift

/-! # Moving an additive Riesz difference through a logarithmically bounded strip -/

noncomputable section

open Complex Set Real MeasureTheory Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.DirichletSeries

private theorem differentiableOn_difference {G : ℂ → ℂ} {x a b : ℝ} (hx : 1 ≤ x) (ha : 1/2 ≤ a)
    (hf : DifferentiableOn ℂ G {s : ℂ | s.re ∈ Icc a b}) :
    DifferentiableOn ℂ (unitDifferenceRieszIntegrand G x) {s : ℂ | s.re ∈ Icc a b} := by
  intro s hs
  have h₀ : s ≠ 0 := by intro h; have := hs.1; simp [h] at this; linarith
  have h₁ : s + 1 ≠ 0 := by intro h; have he := congrArg Complex.re h; simp at he; linarith [hs.1]
  have hd : DifferentiableAt ℂ (fun z : ℂ => z + 1) s := differentiableAt_id.add_const _
  exact ((hf s hs).mul ((hd.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (by linarith : x+1 ≠ 0)))).sub
    (hd.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (by linarith : x ≠ 0))))).differentiableWithinAt).div
      (differentiableAt_id.mul hd).differentiableWithinAt (mul_ne_zero h₀ h₁)

/-- All boundary traces are integrable. Moving the vertical line inside a
pole-free strip with logarithmic growth preserves the integral and retains
a quadratic logarithm bound with the exponent of the left endpoint. -/
theorem integral_unitDifferenceRieszIntegrand_shift {G : ℂ → ℂ} {x a b D : ℝ}
    (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hD : 0 ≤ D)
    (hf : DifferentiableOn ℂ G {s : ℂ | s.re ∈ Icc a b})
    (hG : ∀ s : ℂ, s.re ∈ Icc a b → ‖G s‖ ≤ D * Real.log (|s.im| + 2)) :
    Integrable (fun t : ℝ => unitDifferenceRieszIntegrand G x ((a : ℂ) + (t : ℂ) * I)) ∧
      (∫ t : ℝ, unitDifferenceRieszIntegrand G x ((a : ℂ) + (t : ℂ) * I)) =
        (∫ t : ℝ, unitDifferenceRieszIntegrand G x ((b : ℂ) + (t : ℂ) * I)) ∧
      ‖∫ t : ℝ, unitDifferenceRieszIntegrand G x ((a : ℂ) + (t : ℂ) * I)‖ ≤
        450 * D * x ^ a * (1 + Real.log (x + 2)) ^ 2 := by
  let F := unitDifferenceRieszIntegrand G x
  have hF := differentiableOn_difference hx ha hf
  have hline (c : ℝ) (hc : c ∈ Icc a b) :=
    norm_integral_unitDifferenceRieszIntegrand_le (G := G) hx ⟨ha.trans hc.1, hc.2.trans hb⟩ hD
      ((hF.continuousOn.comp_continuous (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * I) (by fun_prop)
        (fun t => by simpa using hc)).aestronglyMeasurable)
      (fun t => by simpa using hG ((c : ℂ) + (t : ℂ) * I) (by simpa using hc))
  have hleft := hline a ⟨le_rfl,hab⟩
  refine ⟨hleft.1, ?_, hleft.2⟩
  let K := 225 * D * x ^ (2 : ℝ) * (x + 2)
  have hw : Tendsto (fun T : ℝ => K / (T + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Pi.inv_apply] using ((tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).inv_tendsto_atTop.const_mul K)
  refine integral_verticalLine_eq_of_boundary_decay (F := F) hab hF hleft.1 (hline b ⟨hab,le_rfl⟩).1 hw ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  intro c hc y hy
  let s := (c : ℂ) + (y : ℂ) * I
  have hyT : |y| = T := by rcases hy with (h | h) <;> simp_all [abs_of_nonneg]
  have hre : s.re = c := by simp [s]
  have him : |s.im| = T := by simpa [s] using hyT
  have hU : 0 < T + 2 := by linarith
  have hz := norm_unitDifferenceRieszIntegrand_le_logarithmicCutoffWeight (G := G) (s := s) hx
    (show s.re ∈ Icc (1 / 2 : ℝ) 2 by rw [hre]; exact ⟨ha.trans hc.1,hc.2.trans hb⟩) hD (hG s (hre ▸ hc))
  rw [hre, logarithmicCutoffWeight, him] at hz
  have hlog := Real.log_nonneg (by linarith : 1 ≤ T + 2)
  have hpow := Real.rpow_le_rpow_of_exponent_le hx (hc.2.trans hb)
  have hmajor : Real.log (T+2) * min (1 / (T+2)) ((x+2)/(T+2)^2) ≤ (x+2)/(T+2) := by
    calc
      _ ≤ Real.log (T+2) * ((x+2)/(T+2)^2) := mul_le_mul_of_nonneg_left (min_le_right ..) hlog
      _ ≤ (T+2) * ((x+2)/(T+2)^2) := mul_le_mul_of_nonneg_right (Real.log_le_self hU.le) (by positivity)
      _ = _ := by field_simp
  apply hz.trans
  calc
    _ ≤ (225*D*x^(2 : ℝ)) * ((x+2)/(T+2)) := mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (by positivity)) hmajor (mul_nonneg hlog (le_min (by positivity) (by positivity))) (by positivity)
    _ = _ := by dsimp [K]; ring

end AnalyticNumberTheory.DirichletSeries
