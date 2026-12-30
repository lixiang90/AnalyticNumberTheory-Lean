import AnalyticNumberTheory.AnalyticTools.Summation.AbelMainTerm

/-! # Abel summation when only finitely many locations lie below the cutoff -/

noncomputable section
open Finset Filter MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {ι : Type*} (p : ι → ℝ) (c : ι → ℂ)

/-- Cumulative mass through height t. Use this function at heights where
only finitely many indices contribute. -/
def discretePrefixAt (t : ℝ) : ℂ := ∑' i, if p i ≤ t then c i else 0

/-- A single finite set suffices for every prefix up to the upper endpoint. -/
theorem discretePrefixAt_eq_weightedPrefixAt {b t : ℝ} (hb : {i | p i ≤ b}.Finite)
    (ht : t ≤ b) :
    discretePrefixAt p c t = weightedPrefixAt hb.toFinset p c t := by
  apply tsum_eq_sum
  intro i hi
  exact ite_eq_right fun h => hi (hb.mem_toFinset.mpr (h.trans ht))

/-- Integrability of the product of the prefix function and a continuous function
on any interval with only finitely many locations at or below its right endpoint. -/
theorem intervalIntegrable_discretePrefixAt_mul {a b : ℝ} (hab : a ≤ b)
    (hb : {i | p i ≤ b}.Finite) {d : ℝ → ℂ} (hd : ContinuousOn d (Set.Icc a b)) :
    IntervalIntegrable (fun t => discretePrefixAt p c t * d t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have h : Set.EqOn (fun t => discretePrefixAt p c t * d t)
      (fun t => weightedPrefixAt hb.toFinset p c t * d t) (Set.Icc a b) :=
    fun _ ht => congrArg (· * _) (discretePrefixAt_eq_weightedPrefixAt p c hb ht.2)
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (intervalIntegrable_weightedPrefixAt_mul hb.toFinset p c hab hd)).congr_fun h.symm measurableSet_Icc

/-- Abel's identity for a family of real locations. Only finiteness at the
upper cutoff is needed, without an order on indices or distinct locations. -/
theorem abel_summation_of_finite_below {a b : ℝ} (hab : a ≤ b) (hb : {i | p i ≤ b}.Finite)
    {w d : ℝ → ℂ} (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t)
    (hd : ContinuousOn d (Set.Icc a b)) :
    (∑' i, if a < p i ∧ p i ≤ b then c i * w (p i) else 0) =
      discretePrefixAt p c b * w b - discretePrefixAt p c a * w a -
      ∫ t in a..b, discretePrefixAt p c t * d t := by
  have he : (∑' i, if a < p i ∧ p i ≤ b then c i * w (p i) else 0) =
      ∑ i ∈ hb.toFinset.filter (fun i => a < p i ∧ p i ≤ b), c i * w (p i) := by
    rw [sum_filter]
    exact tsum_eq_sum fun i hi => ite_eq_right fun h => hi (hb.mem_toFinset.mpr h.2)
  rw [he, abel_summation_finset _ _ _ hab hw hd,
    discretePrefixAt_eq_weightedPrefixAt p c hb le_rfl,
    discretePrefixAt_eq_weightedPrefixAt p c hb hab]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun t ht => congrArg (· * d t) (discretePrefixAt_eq_weightedPrefixAt p c hb ht.2).symm

/-- A sequence of real locations going to infinity has finite sublevel sets. -/
theorem finite_below_of_tendsto_atTop {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (b : ℝ) :
    {i | q i ≤ b}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hq.eventually_gt_atTop b)
  exact (Set.finite_Iio N).subset fun i hi => lt_of_not_ge fun h => (hN i h).not_ge hi

/-- Partial summation along an unbounded sequence tending to infinity.
No monotonicity of the sequence is needed. -/
theorem abel_summation_sequence {q : ℕ → ℝ} (hq : Tendsto q atTop atTop) (z : ℕ → ℂ)
    {a b : ℝ} (hab : a ≤ b) {w d : ℝ → ℂ}
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b)) :
    (∑' i, if a < q i ∧ q i ≤ b then z i * w (q i) else 0) =
      discretePrefixAt q z b * w b - discretePrefixAt q z a * w a -
      ∫ t in a..b, discretePrefixAt q z t * d t :=
  abel_summation_of_finite_below q z hab (finite_below_of_tendsto_atTop hq b) hw hd

end AnalyticNumberTheory.AnalyticTools.Summation
