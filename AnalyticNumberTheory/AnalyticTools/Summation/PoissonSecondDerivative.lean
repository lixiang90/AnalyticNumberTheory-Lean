import AnalyticNumberTheory.AnalyticTools.Summation.DerivativeLatticeSum
import AnalyticNumberTheory.AnalyticTools.Summation.FourierCorrectionSum
import Mathlib.Order.Filter.AtTopBot.Interval

/-! # Poisson summation with an integrable second derivative -/

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology FourierTransform
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {f g h : ℝ → ℂ} {L R : ℂ}

/-- Poisson summation for a twice continuously differentiable function
whose improper integral converges at both ends and whose second derivative
is absolutely integrable. The spatial sums have independent cutoffs,
whereas the Fourier samples are absolutely summable. -/
theorem poisson_summation_second_derivative (H : ImproperFourierHypotheses f g h L R)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {A B : ι → ℤ}
    (ha : Tendsto A l atBot) (hb : Tendsto B l atTop) :
    Summable (fun k : ℤ => secondDerivativeTransform (L+R) h k) ∧
    Tendsto (fun i => ∑ n ∈ Finset.Ioc (A i) (B i), f n) l
      (𝓝 (∑' k : ℤ, secondDerivativeTransform (L+R) h k)) := by
  have hs := hasSum_secondDerivativeTransform (L+R) H.integrable
  rw [hs.tsum_eq]
  exact ⟨hs.summable,tendsto_integerSum_of_improper_second_derivative H ha hb⟩

/-- The two ends can in particular tend to infinity independently in
the product filter. This is stronger than a symmetric principal value. -/
theorem poisson_summation_two_cutoffs (H : ImproperFourierHypotheses f g h L R) :
    Tendsto (fun p : ℤ × ℤ => ∑ n ∈ Finset.Ioc p.1 p.2, f n)
      (atBot ×ˢ atTop) (𝓝 (∑' k : ℤ, secondDerivativeTransform (L+R) h k)) :=
  (poisson_summation_second_derivative H tendsto_fst tendsto_snd).2

/-- Ordinary integrability gives separate convergence of both one-sided
integrals, so the improper hypotheses apply. -/
theorem improperFourierHypotheses_of_integrable
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) (hfi : Integrable f) :
    ImproperFourierHypotheses f g h (∫ t in Iic (0:ℝ), f t) (∫ t in Ioi (0:ℝ), f t) :=
  ⟨hf,hg,hc,hi,intervalIntegral_tendsto_integral_Iic _ hfi.integrableOn tendsto_id,
    intervalIntegral_tendsto_integral_Ioi _ hfi.integrableOn tendsto_id⟩

private theorem summable_cell_integrals {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} (hi : Integrable F) :
    Summable (fun n : ℤ => ∫ t in (n:ℝ)..(n:ℝ)+1, F t) ∧
    Summable (fun n : ℤ => ∫ t in (n:ℝ)..(n:ℝ)-1, F t) := by
  constructor
  · simpa using (hi.hasSum_intervalIntegral 0).summable
  · have he : (fun n : ℤ => ∫ t in (n:ℝ)..(n:ℝ)-1, F t) =
        (fun n : ℤ => -(∫ t in -1+(n:ℝ)..-1+(n:ℝ)+1, F t)) := by
      funext n
      rw [show -1+(n:ℝ)+1 = n by ring,show -1+(n:ℝ) = n-1 by ring,
        intervalIntegral.integral_symm]
    rw [he]
    exact (hi.hasSum_intervalIntegral (-1)).summable.neg

/-- Absolute integrability of both f and its second derivative implies
absolute summability of the integer samples of f and its first derivative.
The two neighboring unit integrals recover both quantities. -/
theorem summable_samples_of_integrable_second_derivative
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) (hfi : Integrable f) :
    Summable (fun n : ℤ => f n) ∧ Summable (fun n : ℤ => g n) := by
  obtain ⟨ha,hb⟩ := summable_cell_integrals hfi
  obtain ⟨ha',hb'⟩ := summable_cell_integrals hi.norm
  have h₁ : Summable (fun n : ℤ => integralTaylorRemainder h n (n+1)) :=
    ha'.abs.of_norm_bounded fun n => norm_integralTaylorRemainder_le hi (by simp)
  have h₂ : Summable (fun n : ℤ => integralTaylorRemainder h n (n-1)) :=
    hb'.abs.of_norm_bounded fun n => norm_integralTaylorRemainder_le hi (by simp)
  have hu := ha.sub h₁
  have hv := hb.sub h₂
  constructor
  · apply ((hu.sub hv).div_const 2).congr
    intro n
    simp only [integral_taylor_linear hf hg hc,add_sub_cancel_right]
    push_cast
    ring
  · apply (hu.add hv).congr
    intro n
    simp only [integral_taylor_linear hf hg hc,add_sub_cancel_right]
    push_cast
    ring

/-- Both sides of Poisson summation converge absolutely if f and its
continuous second derivative are integrable. -/
theorem poisson_summation_integrable_second_derivative
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) (hfi : Integrable f) :
    Summable (fun n : ℤ => f n) ∧ Summable (fun k : ℤ => 𝓕 f k) ∧
    (∑' n : ℤ, f n) = ∑' k : ℤ, 𝓕 f k := by
  have H := improperFourierHypotheses_of_integrable hf hg hc hi hfi
  have hs := (summable_samples_of_integrable_second_derivative hf hg hc hi hfi).1
  have ht := poisson_summation_two_cutoffs H
  have hS := (hasSum_secondDerivativeTransform
    ((∫ t in Iic (0:ℝ), f t) + ∫ t in Ioi (0:ℝ), f t) hi).summable
  simp_rw [secondDerivativeTransform_eq_fourier H hfi] at ht hS
  exact ⟨hs,hS,tendsto_nhds_unique (hs.hasSum.comp Finset.tendsto_Ioc_atBot_prod_atTop) ht⟩

end AnalyticNumberTheory.AnalyticTools.Summation
