import AnalyticNumberTheory.AnalyticTools.Summation.AbelSteps

/-! # Transporting a summatory error through a complex weight -/

noncomputable section
open Finset MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- If the summatory function P in Abel's identity is approximated by F,
the weighted sum has main term ∫ F' w. The remaining terms involve only
the discrepancy P−F and the weight. -/
theorem abel_main_term {a b : ℝ} (hab : a ≤ b) {P F g w d : ℝ → ℂ} {Z : ℂ}
    (hAbel : Z = P b * w b - P a * w a - ∫ t in a..b, P t * d t)
    (hi : IntervalIntegrable (fun t => P t * d t) volume a b)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b)) :
    Z - (∫ t in a..b, g t * w t) =
      (P b - F b) * w b - (P a - F a) * w a - ∫ t in a..b, (P t - F t) * d t := by
  have hFC : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have inI {t : ℝ} (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc a b := by
    simpa only [Set.uIcc_of_le hab] using ht
  have hiF : IntervalIntegrable (fun t => F t * d t) volume a b :=
    (hFC.mul hd).intervalIntegrable_of_Icc hab
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hF t (inI ht)) (fun t ht => hw t (inI ht))
    (hg.intervalIntegrable_of_Icc hab) (hd.intervalIntegrable_of_Icc hab)
  simp_rw [sub_mul]
  rw [hAbel,intervalIntegral.integral_sub hi hiF,hparts]
  ring

/-- A uniform error M in the summatory function costs the two boundary
norms and the integral of the norm of the derivative, each multiplied
by M. No monotonicity or reality assumption on w is needed. -/
theorem norm_abel_main_term {a b M : ℝ} (hab : a ≤ b) {P F g w d : ℝ → ℂ} {Z : ℂ}
    (hAbel : Z = P b * w b - P a * w a - ∫ t in a..b, P t * d t)
    (hi : IntervalIntegrable (fun t => P t * d t) volume a b)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖P t - F t‖ ≤ M) :
    ‖Z - (∫ t in a..b, g t * w t)‖ ≤ M * (‖w a‖ + ‖w b‖ + ∫ t in a..b, ‖d t‖) := by
  have hFC : ContinuousOn F (Set.Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hE : IntervalIntegrable (fun t => (P t - F t) * d t) volume a b := by
    simpa only [sub_mul, Pi.mul_apply] using hi.sub ((hFC.mul hd).intervalIntegrable_of_Icc hab)
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a b) (z : ℂ) : ‖(P t - F t)*z‖ ≤ M*‖z‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)
  have hI : ‖∫ t in a..b, (P t - F t)*d t‖ ≤ M * ∫ t in a..b, ‖d t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hE.norm
        ((hd.norm.intervalIntegrable_of_Icc hab).const_mul _) fun t ht => hbound t ht _)
  rw [abel_main_term hab hAbel hi hF hg hw hd]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add (hbound b ⟨hab,le_rfl⟩ _) (hbound a ⟨le_rfl,hab⟩ _))) hI).trans_eq ?_)
  ring

/-- Exact main term and remainder for masses at arbitrary real locations. -/
theorem abel_summation_finset_main_term {ι : Type*} (S : Finset ι) (p : ι → ℝ) (c : ι → ℂ)
    {a b : ℝ} (hab : a ≤ b) {F g w d : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b)) :
    (∑ i ∈ S.filter (fun i => a < p i ∧ p i ≤ b), c i * w (p i)) -
      (∫ t in a..b, g t * w t) =
      (weightedPrefixAt S p c b - F b) * w b - (weightedPrefixAt S p c a - F a) * w a -
      ∫ t in a..b, (weightedPrefixAt S p c t - F t) * d t :=
  abel_main_term hab (abel_summation_finset S p c hab hw hd)
    (intervalIntegrable_weightedPrefixAt_mul S p c hab hd) hF hg hw hd

end AnalyticNumberTheory.AnalyticTools.Summation
