import AnalyticNumberTheory.AnalyticTools.Summation.Abel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Multiplicative smoothing from a summatory function -/

noncomputable section
open Real Filter Finset MeasureTheory
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Finite summation by parts for a weight given by its integral on (0,y].
A change in the order of summation replaces the dilates by the cumulative
weight through the smaller of N and x/t. -/
theorem sum_integrated_dilates (w : ℕ → ℝ) {D : ℝ → ℝ}
    (hD : IntegrableOn D (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ d ∈ Icc 1 N, w d * ∫ t in Set.Ioc 0 (x/d), D t) =
      ∫ t in Set.Ioi 0, (∑ d ∈ Icc 1 (min N ⌊x/t⌋₊), w d)*D t := by
  let a (d : ℕ) := (Set.Iic (x/d)).indicator (fun t => w d * D t)
  have hi (d : ℕ) : IntegrableOn (a d) (Set.Ioi 0) :=
    (hD.const_mul _).indicator measurableSet_Iic
  have hrow (d : ℕ) : (∫ t in Set.Ioi 0, a d t) = w d * ∫ t in Set.Ioc 0 (x/d), D t := by
    rw [show a d = (Set.Iic (x/d)).indicator (fun t => w d*D t) from rfl,
      setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, integral_const_mul]
  simp_rw [← hrow]
  rw [← integral_finsetSum _ (fun d _ => hi d)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0 < t := ht
  have hf : (Icc 1 N).filter (fun d : ℕ => t ≤ x/d) = Icc 1 (min N ⌊x/t⌋₊) := by
    ext d
    by_cases h : 1 ≤ d
    · have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr h
      simp only [mem_filter, mem_Icc, h, true_and, le_min_iff, Nat.le_floor_iff (div_nonneg hx.le ht₀.le),
        le_div_iff₀ hd, le_div_iff₀ ht₀, mul_comm t (d : ℝ)]
    · simp [h]
  change (∑ d ∈ Icc 1 N, a d t) = (∑ d ∈ Icc 1 (min N ⌊x/t⌋₊), w d) * D t
  rw [← hf, sum_mul, sum_filter]
  apply sum_congr rfl
  intro d _
  rfl

/-- For a nonnegative sequence, an integrable majorant involving its
summatory function permits the infinite dilate sum to be integrated termwise. -/
theorem tsum_integrated_dilates {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (w₀ : w 0 = 0)
    {D : ℝ → ℝ} (hD : IntegrableOn D (Set.Ioi 0)) {x : ℝ} (hx : 0 < x)
    (hB : IntegrableOn (fun t => (∑ d ∈ Icc 1 ⌊x/t⌋₊, w d)*|D t|) (Set.Ioi 0))
    (hs : Summable (fun d : ℕ => w d * ∫ t in Set.Ioc 0 (x/d), D t)) :
    (∑' d : ℕ, w d * ∫ t in Set.Ioc 0 (x/d), D t) =
      ∫ t in Set.Ioi 0, (∑ d ∈ Icc 1 ⌊x/t⌋₊, w d)*D t := by
  let W (M : ℕ) := ∑ d ∈ Icc 1 M, w d
  let P (N : ℕ) (t : ℝ) := W (min N ⌊x/t⌋₊)*D t
  have hm (N : ℕ) : AEStronglyMeasurable (P N) (volume.restrict (Set.Ioi 0)) := by
    have hfloor : Measurable (fun t : ℝ => min N ⌊x/t⌋₊) := by fun_prop
    exact ((measurable_of_countable W).comp hfloor).aestronglyMeasurable.mul hD.aestronglyMeasurable
  have hb (N : ℕ) (t : ℝ) : ‖P N t‖ ≤ W ⌊x/t⌋₊ * |D t| := by
    dsimp only [P]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sum_nonneg (fun n _ => hw n) : 0 ≤ W _)]
    exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (min_le_right N _)) (fun n _ _ => hw n)) (abs_nonneg _)
  have he (t : ℝ) : Tendsto (fun N => P N t) atTop (𝓝 (W ⌊x/t⌋₊ * D t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌊x/t⌋₊] with N hN
    simp [P, min_eq_right hN]
  have hlim := tendsto_integral_of_dominated_convergence (fun t => W ⌊x/t⌋₊ * |D t|) hm hB
    (fun N => ae_of_all _ (hb N)) (ae_of_all _ he)
  have hs' := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hs' (hlim.congr' ?_)
  apply Eventually.of_forall
  intro N
  change (∫ t in Set.Ioi 0, W (min N ⌊x/t⌋₊)*D t) =
    ∑ d ∈ range (N+1), w d * ∫ t in Set.Ioc 0 (x/d), D t
  rw [← sum_integrated_dilates w hD hx, Nat.range_succ_eq_Icc_zero,
    ← sum_Ioc_add_eq_sum_Icc (Nat.zero_le N), w₀, zero_mul, add_zero, ← Icc_add_one_left_eq_Ioc, zero_add]

end AnalyticNumberTheory.AnalyticTools.Summation
