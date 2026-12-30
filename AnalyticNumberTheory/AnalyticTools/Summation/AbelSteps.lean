import AnalyticNumberTheory.AnalyticTools.Summation.WeightedIntegrals

/-! # Abel summation at arbitrary real locations

The locations can repeat, lie on either side of zero, and be indexed
by any finite set. No ordering or positivity of the masses is assumed.
-/

noncomputable section
open Finset MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Total mass at locations no greater than t, counting each index separately. -/
def weightedPrefixAt {ι : Type*} (S : Finset ι) (p : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, if p i ≤ t then c i else 0

private theorem intervalIntegrable_weighted_atom {a b : ℝ} (hab : a ≤ b)
    {d : ℝ → ℂ} (hd : ContinuousOn d (Set.Icc a b)) (p : ℝ) (c : ℂ) :
    IntervalIntegrable (fun t => (if p ≤ t then c else 0) * d t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have he : (fun t => (if p ≤ t then c else 0) * d t) =
      (Set.Ici p).indicator (fun t => c * d t) := by
    funext t
    by_cases h : p ≤ t <;> simp [h]
  rw [he]
  exact (hd.integrableOn_Icc.const_mul c).indicator measurableSet_Ici

/-- Integrability of a finite step function times a continuous weight. -/
theorem intervalIntegrable_weightedPrefixAt_mul {ι : Type*} (S : Finset ι)
    (p : ι → ℝ) (c : ι → ℂ) {a b : ℝ} (hab : a ≤ b)
    {d : ℝ → ℂ} (hd : ContinuousOn d (Set.Icc a b)) :
    IntervalIntegrable (fun t => weightedPrefixAt S p c t * d t) volume a b := by
  simp only [weightedPrefixAt,sum_mul]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact integrable_finsetSum _ fun i _ =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (intervalIntegrable_weighted_atom hab hd (p i) (c i))

private theorem atom_abel {a b : ℝ} (hab : a ≤ b) {w d : ℝ → ℂ}
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t)
    (hd : ContinuousOn d (Set.Icc a b)) (p : ℝ) (c : ℂ) :
    (if a < p ∧ p ≤ b then c * w p else 0) =
      (if p ≤ b then c else 0) * w b - (if p ≤ a then c else 0) * w a -
      ∫ t in a..b, (if p ≤ t then c else 0) * d t := by
  let G := fun t => (if p ≤ t then c else 0) * d t
  have h₀ {u : ℝ} (hu : a ≤ u) (hup : u ≤ p) : (∫ t in a..u, G t) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hu (g := fun _ => (0:ℂ)) (by
      intro t ht
      simp [G,not_le.mpr (ht.2.trans_le hup)])]
    simp
  have h₁ {u : ℝ} (hu : a ≤ u) (hub : u ≤ b) (hpu : p ≤ u) :
      (∫ t in u..b, G t) = c * (w b - w u) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hub (g := fun t => c * d t) (by
      intro t ht
      simp [G,hpu.trans ht.1.le]),intervalIntegral.integral_const_mul]
    have hs := Set.Icc_subset_Icc_left (b := b) hu
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (fun t ht =>
      hw t (hs (by simpa only [Set.uIcc_of_le hub] using ht)))
      ((hd.mono hs).intervalIntegrable_of_Icc hub)]
  change _ = _ - ∫ t in a..b, G t
  by_cases hpa : p ≤ a
  · rw [h₁ le_rfl hab hpa]
    simp [hpa,hpa.trans hab,hpa.not_gt,mul_sub]
  by_cases hpb : p ≤ b
  · have hap := lt_of_not_ge hpa
    have ha := intervalIntegrable_weighted_atom hap.le (hd.mono (Set.Icc_subset_Icc_right hpb)) p c
    have hb := intervalIntegrable_weighted_atom hpb (hd.mono (Set.Icc_subset_Icc_left hap.le)) p c
    rw [← intervalIntegral.integral_add_adjacent_intervals (f := G) ha hb,
      h₀ hap.le le_rfl,h₁ hap.le hpb le_rfl]
    simp [hpa,hpb,hap,mul_sub]
  · rw [h₀ hab (lt_of_not_ge hpb).le]
    simp [hpa,hpb]

/-- Abel summation for a finite weighted set of real locations. A mass
at a is excluded, a mass at b included. The derivative is supplied
explicitly to allow a closed formula for the weight. -/
theorem abel_summation_finset {ι : Type*} (S : Finset ι) (p : ι → ℝ) (c : ι → ℂ)
    {a b : ℝ} (hab : a ≤ b) {w d : ℝ → ℂ}
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b)) :
    (∑ i ∈ S.filter (fun i => a < p i ∧ p i ≤ b), c i * w (p i)) =
      weightedPrefixAt S p c b * w b - weightedPrefixAt S p c a * w a -
      ∫ t in a..b, weightedPrefixAt S p c t * d t := by
  simp only [weightedPrefixAt,sum_mul,sum_filter]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    intervalIntegrable_weighted_atom hab hd (p i) (c i)),← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => atom_abel hab hw hd (p i) (c i)

end AnalyticNumberTheory.AnalyticTools.Summation
