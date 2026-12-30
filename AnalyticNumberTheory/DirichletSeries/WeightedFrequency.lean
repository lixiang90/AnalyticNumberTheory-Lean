import AnalyticNumberTheory.DirichletSeries.GeneralFrequency
import AnalyticNumberTheory.AnalyticTools.Summation.AbelFrequencies

/-! # General Dirichlet series with a differentiable cutoff weight -/

noncomputable section
open Finset MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable (F : DirichletFrequency)

/-- The prefix function of the exponential masses agrees with the usual
frequency cutoff, including the possible frequency at zero. -/
theorem discretePrefixAt_eq_summatory (a : ℕ → ℂ) (s : ℂ) (t : ℝ) :
    discretePrefixAt F (fun n => a n * Complex.exp (-s * F n)) t = F.summatory a s t := by
  unfold discretePrefixAt summatory partialSum
  rw [tsum_eq_sum (s := range (F.count t)) (fun n hn =>
    ite_eq_right (fun h => hn (mem_range.mpr (F.lt_count_iff.mpr h))))]
  exact sum_congr rfl fun n hn => ite_eq_left (F.lt_count_iff.mp (mem_range.mp hn))

/-- In a general Dirichlet series, the half-open height interval (u,v] selects
the index interval from count u inclusive to count v exclusive. -/
theorem tsum_Ioc_eq_sum_Ico (c : ℕ → ℂ) (u v : ℝ) :
    (∑' n, if u < F n ∧ F n ≤ v then c n else 0) =
      ∑ n ∈ Ico (F.count u) (F.count v), c n := by
  have he (n : ℕ) : n ∈ Ico (F.count u) (F.count v) ↔ u < F n ∧ F n ≤ v := by
    rw [mem_Ico, ← not_lt, F.lt_count_iff, F.lt_count_iff, not_le]
  rw [tsum_eq_sum (s := Ico (F.count u) (F.count v)) (fun n hn =>
    ite_eq_right (fun h => hn ((he n).mpr h)))]
  exact sum_congr rfl fun n hn => ite_eq_left ((he n).mp hn)

/-- A differentiable weight on the frequencies can be transferred to the
summatory function at any complex parameter, including outside the region
of convergence of the infinite series. -/
theorem summatory_abel_weight (a : ℕ → ℂ) (s : ℂ) {u v : ℝ} (huv : u ≤ v)
    {w d : ℝ → ℂ} (hw : ∀ t ∈ Set.Icc u v, HasDerivAt w (d t) t)
    (hd : ContinuousOn d (Set.Icc u v)) :
    (∑ n ∈ Ico (F.count u) (F.count v), a n * Complex.exp (-s * F n) * w (F n)) =
      F.summatory a s v * w v - F.summatory a s u * w u -
      ∫ t in u..v, F.summatory a s t * d t := by
  have h := abel_summation_sequence F.tendsto_atTop (fun n => a n * Complex.exp (-s * F n))
    huv hw hd
  simpa only [F.tsum_Ioc_eq_sum_Ico, F.discretePrefixAt_eq_summatory] using h

/-- A uniform approximation to the ordinary cutoff of a general Dirichlet
series gives a quantitative approximation for every differentiable weight. -/
theorem norm_summatory_weight_sub_integral (a : ℕ → ℂ) (s : ℂ) {u v M : ℝ} (huv : u ≤ v)
    {G g w d : ℝ → ℂ} (hG : ∀ t ∈ Set.Icc u v, HasDerivAt G (g t) t)
    (hg : ContinuousOn g (Set.Icc u v)) (hw : ∀ t ∈ Set.Icc u v, HasDerivAt w (d t) t)
    (hd : ContinuousOn d (Set.Icc u v))
    (hM : ∀ t ∈ Set.Icc u v, ‖F.summatory a s t - G t‖ ≤ M) :
    ‖(∑ n ∈ Ico (F.count u) (F.count v), a n * Complex.exp (-s * F n) * w (F n)) -
      (∫ t in u..v, g t * w t)‖ ≤ M * (‖w u‖ + ‖w v‖ + ∫ t in u..v, ‖d t‖) := by
  have hi := intervalIntegrable_discretePrefixAt_mul F (fun n => a n * Complex.exp (-s * F n))
    huv (finite_below_of_tendsto_atTop F.tendsto_atTop v) hd
  simp only [F.discretePrefixAt_eq_summatory] at hi
  exact norm_abel_main_term huv (F.summatory_abel_weight a s huv hw hd) hi hG hg hw hd hM

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
