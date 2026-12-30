import AnalyticNumberTheory.AnalyticTools.Summation.ImproperEulerSummation

/-! # The ordered lattice sum of a first derivative -/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- A sawtooth factor can be inserted into an absolutely convergent integral. -/
theorem integrable_sawtooth_mul_complex {h : ℝ → ℂ} (hi : Integrable h) :
    Integrable (fun t => (sawtooth t:ℂ) * h t) := by
  have hm : Measurable (fun t => (sawtooth t:ℂ)) :=
    continuous_ofReal.measurable.comp (measurable_fract.sub_const _)
  apply (hi.norm.const_mul (1/2:ℝ)).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  refine ae_of_all _ fun t => ?_
  change ‖(sawtooth t:ℂ) * h t‖ ≤ 1/2 * ‖h t‖
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (sawtooth_abs_le _) (norm_nonneg _)

/-- Ordered convergence of the first derivative on the lattice. The
independently moving endpoints give the integral of the sawtooth times
the second derivative, even when f itself has only an improper integral. -/
theorem tendsto_derivative_integerSum {f g h : ℝ → ℂ} {L R : ℂ}
    (H : ImproperFourierHypotheses f g h L R)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {A B : ι → ℤ}
    (ha : Tendsto A l atBot) (hb : Tendsto B l atTop) :
    Tendsto (fun i => ∑ n ∈ Finset.Ioc (A i) (B i), g n) l
      (𝓝 (∫ t, (sawtooth t:ℂ) * h t)) := by
  have hA : Tendsto (fun i => (A i:ℝ)) l atBot := tendsto_intCast_atBot_iff.mpr ha
  have hB : Tendsto (fun i => (B i:ℝ)) l atTop := tendsto_intCast_atTop_iff.mpr hb
  obtain ⟨hfl,hgl⟩ :=
    tendsto_zero_of_improper_second_derivative_atBot H.first H.second H.continuous H.integrable H.left
  obtain ⟨hfr,hgr⟩ :=
    tendsto_zero_of_improper_second_derivative_atTop H.first H.second H.continuous H.integrable H.right
  have h₁ := (hfr.comp hB).sub (hfl.comp hA)
  have h₂ := intervalIntegral_tendsto_integral (integrable_sawtooth_mul_complex H.integrable) hA hB
  have h₃ := ((hgr.comp hB).sub (hgl.comp hA)).div_const (2:ℂ)
  have hlim := (h₁.add h₂).add h₃
  simp only [sub_zero,zero_div,zero_add,add_zero] at hlim
  apply hlim.congr'
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (H.second t).continuousAt
  filter_upwards [ha.eventually (eventually_le_atBot 0),hb.eventually (eventually_ge_atTop 0)]
    with i hi hi'
  have hle : (A i:ℝ) ≤ B i := by exact_mod_cast hi.trans hi'
  have he := euler_maclaurin_first_order_Ioc_int_complex hle
    (fun t _ => H.second t) H.continuous.continuousOn
  rw [Int.floor_intCast,Int.floor_intCast,sawtooth_intCast,sawtooth_intCast,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H.first t)
      (hc.intervalIntegrable _ _)] at he
  rw [he]
  dsimp only [Function.comp_apply]
  push_cast
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
