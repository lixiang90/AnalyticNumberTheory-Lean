import AnalyticNumberTheory.AnalyticTools.Summation.PoissonMidpoints

/-! # Finite Poisson summation for functions of bounded variation -/

noncomputable section
open MeasureTheory Set Filter Function Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Extending by zero allows the endpoints of a Fourier integral to be
moved outwards without changing its value. -/
theorem intervalFourierSample_zeroExtension (f : ℝ → ℂ) {a b c d : ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (k : ℤ) :
    intervalFourierSample ((Icc a b).indicator f) c d k = intervalFourierSample f a b k := by
  rw [intervalFourierSample, intervalFourierSample,
    intervalIntegral.integral_of_le (hca.trans (hab.trans hbd)), intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ Icc a b
  · have ht' : t ∈ Icc c d := ⟨hca.trans ht.1,ht.2.trans hbd⟩
    rw [indicator_of_mem ht',indicator_of_mem ht,indicator_of_mem ht]
  · by_cases ht' : t ∈ Icc c d
    · rw [indicator_of_mem ht', indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
    · rw [indicator_of_notMem ht', indicator_of_notMem ht]

/-- Finite Poisson summation for complex functions of bounded variation
on an arbitrary compact real interval. Frequencies are taken symmetrically,
jumps are counted at their midpoints and endpoints with half weight.
The assigned values at the jumps do not affect the result. -/
theorem poisson_summation_interval_bv {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hv : BoundedVariationOn f (Icc a b)) :
    Tendsto (poissonPartialSum f a b) atTop
      (𝓝 (∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, intervalMidpoint f a b n)) := by
  have hAB : ⌊a⌋ ≤ ⌈b⌉ := (Int.floor_mono hab).trans (Int.floor_le_ceil b)
  have H := poisson_unitCells (boundedVariationOn_zeroExtension hab hv) hAB
  simp_rw [fourierMidpoint_zeroExtension hab hv] at H
  have hs : Finset.Icc ⌈a⌉ ⌊b⌋ ⊆ Finset.Icc ⌊a⌋ ⌈b⌉ :=
    Finset.Icc_subset_Icc (Int.floor_le_ceil a) (Int.floor_le_ceil b)
  rw [Finset.sum_subset hs (fun n _ hn => intervalMidpoint_outside f
    (fun h => hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h.1,Int.le_floor.mpr h.2⟩)))]
  apply H.congr
  intro N
  unfold poissonPartialSum
  exact Finset.sum_congr rfl fun k _ => intervalFourierSample_zeroExtension f
    (by linarith [Int.floor_le a]) hab (by linarith [Int.le_ceil b]) k

/-- Integer-endpoint version of finite Poisson summation. -/
theorem poisson_summation_integer_interval_bv {A B : ℤ} (hAB : A ≤ B) {f : ℝ → ℂ}
    (hv : BoundedVariationOn f (Icc (A:ℝ) (B:ℝ))) :
    Tendsto (poissonPartialSum f A B) atTop
      (𝓝 (∑ n ∈ Finset.Icc A B, intervalMidpoint f A B n)) := by
  simpa only [Int.ceil_intCast, Int.floor_intCast] using
    poisson_summation_interval_bv (by exact_mod_cast hAB) hv

/-- On a unit interval starting at an integer, the symmetric Fourier sums
at the seam converge to the average of the two inward limits. -/
theorem poisson_summation_single_period (n : ℤ) {f : ℝ → ℂ}
    (hv : BoundedVariationOn f (Icc (n:ℝ) ((n:ℝ)+1))) :
    Tendsto (poissonPartialSum f n ((n:ℝ)+1)) atTop
      (𝓝 ((rightLim f n + leftLim f ((n:ℝ)+1))/2)) := by
  have h := poisson_summation_integer_interval_bv (show n ≤ n+1 by omega)
    (f := f) (by push_cast; exact hv)
  have he : Finset.Icc n (n+1) = {n,n+1} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hn : (n:ℝ) < (n:ℝ)+1 := by linarith
  rw [he, Finset.sum_insert (by simp), Finset.sum_singleton, Int.cast_add, Int.cast_one,
    intervalMidpoint_left _ hn,intervalMidpoint_right _ hn,← add_div] at h
  exact h

end AnalyticNumberTheory.AnalyticTools.Summation
