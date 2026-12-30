import AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourier
import AnalyticNumberTheory.AnalyticTools.Summation.IntegerEulerMaclaurin

/-! # Euler summation on the line with independent endpoints -/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- The second-order correction integral in Euler summation is absolutely
convergent as soon as the second derivative is integrable. -/
theorem integrable_bernoulliKernel_two_mul {h : ℝ → ℂ} (hi : Integrable h) :
    Integrable (fun t => (bernoulliKernel 2 t:ℂ) * h t) := by
  have hc : Continuous (fun t => (bernoulliKernel 2 t:ℂ)) :=
    continuous_ofReal.comp (continuous_bernoulliKernel (by decide))
  apply (hi.norm.const_mul (1/12:ℝ)).mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  refine ae_of_all _ fun t => ?_
  change ‖(bernoulliKernel 2 t:ℂ) * h t‖ ≤ 1/12 * ‖h t‖
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (bernoulliKernel_two_abs_le _) (norm_nonneg _)

/-- The second-order complex Euler formula on integer intervals,
with the boundary derivative term displayed separately. -/
theorem euler_integer_second_derivative {f g h : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) {M N : ℤ} (hMN : M ≤ N) :
    (∑ n ∈ Finset.Ioc M N, f n) = (∫ t in (M:ℝ)..N, f t) + (f N - f M)/2 +
      (bernoulliKernel 2 0:ℂ) * (g N - g M) -
      ∫ t in (M:ℝ)..N, (bernoulliKernel 2 t:ℂ) * h t := by
  let D : ℕ → ℝ → ℂ := fun n => if n = 0 then f else if n = 1 then g else h
  have hD : ∀ j < 2*1, ∀ t ∈ Icc (M:ℝ) N, HasDerivAt (D j) (D (j+1) t) t := by
    intro j hj t _
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hf t
    · exact hg t
  have he := euler_maclaurin_integer_remainder hMN (le_refl 1) D hD
    (show ContinuousOn (D (2*1)) _ from hc.continuousOn)
  have hb : Continuous (fun t => (bernoulliKernel 2 t:ℂ)) :=
    continuous_ofReal.comp (continuous_bernoulliKernel (by decide))
  have hi : IntervalIntegrable (fun t => (bernoulliKernel 2 t:ℂ) * h t) volume M N :=
    (hb.mul hc).intervalIntegrable _ _
  simp [D, sub_mul] at he
  rw [intervalIntegral.integral_sub ((hc.intervalIntegrable _ _).const_mul _) hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hg t) (hc.intervalIntegrable _ _)] at he
  rw [he]
  ring

/-- The integer samples admit a two-sided ordered sum. The left and
right integer cutoffs tend independently to their respective infinities. -/
theorem tendsto_integerSum_of_improper_second_derivative {f g h : ℝ → ℂ} {L R : ℂ}
    (H : ImproperFourierHypotheses f g h L R)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {A B : ι → ℤ}
    (ha : Tendsto A l atBot) (hb : Tendsto B l atTop) :
    Tendsto (fun i => ∑ n ∈ Finset.Ioc (A i) (B i), f n) l
      (𝓝 (L+R - ∫ t, (bernoulliKernel 2 t:ℂ) * h t)) := by
  have hA : Tendsto (fun i => (A i:ℝ)) l atBot := tendsto_intCast_atBot_iff.mpr ha
  have hB : Tendsto (fun i => (B i:ℝ)) l atTop := tendsto_intCast_atTop_iff.mpr hb
  obtain ⟨hfl,hgl⟩ :=
    tendsto_zero_of_improper_second_derivative_atBot H.first H.second H.continuous H.integrable H.left
  obtain ⟨hfr,hgr⟩ :=
    tendsto_zero_of_improper_second_derivative_atTop H.first H.second H.continuous H.integrable H.right
  have h₁ := tendsto_improper_integral H hA hB
  have h₂ := ((hfr.comp hB).sub (hfl.comp hA)).div_const (2:ℂ)
  have h₃ := ((hgr.comp hB).sub (hgl.comp hA)).const_mul (bernoulliKernel 2 0:ℂ)
  have h₄ := intervalIntegral_tendsto_integral (integrable_bernoulliKernel_two_mul H.integrable) hA hB
  have hlim := ((h₁.add h₂).add h₃).sub h₄
  simp only [sub_zero,zero_div,mul_zero,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [ha.eventually (eventually_le_atBot 0),hb.eventually (eventually_ge_atTop 0)]
    with i hi hi'
  exact (euler_integer_second_derivative H.first H.second H.continuous (hi.trans hi')).symm

end AnalyticNumberTheory.AnalyticTools.Summation
