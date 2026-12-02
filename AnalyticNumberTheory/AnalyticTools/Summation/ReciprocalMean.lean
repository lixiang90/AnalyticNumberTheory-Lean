import AnalyticNumberTheory.AnalyticTools.Summation.Abel
import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! # Harmonic weighting of a summatory discrepancy

If the unweighted partial sums of c are O(x/log²x), the sums of c(n)/n
have a limiting constant with an O(1/log x) tail. The constant can be
based at any point beyond which the pointwise discrepancy bound holds.
-/

noncomputable section

open Finset Filter MeasureTheory Set Asymptotics
open AnalyticNumberTheory.DivisorProblems
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Abel summation for the change in harmonic weights between two positive real cutoffs. -/
theorem partialSum_div_sub_eq_integral (c : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    partialSum (fun n => c n / n) b - partialSum (fun n => c n / n) a =
      partialSum c b / b - partialSum c a / a + ∫ t in Ioc a b, partialSum c t / t ^ 2 := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      deriv (fun u : ℝ => u⁻¹) t = -(t ^ 2)⁻¹ := by
    simp
  have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc a b) :=
    ((continuousOn_pow (s := Set.Icc a b) 2).inv₀ fun t ht => pow_ne_zero 2 (ha.trans_le ht.1).ne').neg
  have h := abel_summation_Ioc_one (f := fun u : ℝ => u⁻¹) c ha.le hab
    (fun t ht => (hasDerivAt_inv (ha.trans_le ht.1).ne').differentiableAt) (hc.congr hd)
  rw [intervalIntegral.integral_of_le hab] at h
  have hI : (∫ t in Set.Ioc a b, partialSum c t * deriv (fun u : ℝ => u⁻¹) t) =
      -(∫ t in Set.Ioc a b, partialSum c t / t ^ 2) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t ⟨ht.1.le, ht.2⟩]
    ring
  change _ = partialSum c b * _ - partialSum c a * _ -
    ∫ t in Set.Ioc a b, partialSum c t * deriv (fun u : ℝ => u⁻¹) t at h
  rw [hI, sub_neg_eq_add] at h
  let w (n : ℕ) := c n / n
  have hs := sum_Ioc_consecutive w (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)
  rw [partialSum_eq_sum_Ioc, partialSum_eq_sum_Ioc, ← hs, add_sub_cancel_left]
  simpa only [w, div_eq_mul_inv] using h

/-- An explicit constant and two error terms after a chosen cutoff X.
Only the discrepancy for t ≥ X is needed. -/
theorem exists_partialSum_div_sub_le_of_log_sq (c : ℕ → ℝ) {K X : ℝ}
    (hX : 1 < X) (hA : ∀ t, X ≤ t → |partialSum c t| ≤ K * t / (Real.log t) ^ 2) :
    ∃ M : ℝ, ∀ x, X ≤ x → |partialSum (fun n => c n / n) x - M| ≤
      K / Real.log x ^ 2 + K / Real.log x := by
  let F (t : ℝ) := partialSum c t / t ^ 2
  have hmeas : Measurable F := ((measurable_from_top (f := fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n)).comp
    Nat.measurable_floor).div (measurable_id.pow_const 2)
  have hB {t : ℝ} (ht : X ≤ t) : ‖F t‖ ≤ K * (t⁻¹ / Real.log t ^ 2) := by
    have ht0 : 0 < t := (zero_lt_one.trans hX).trans_le ht
    rw [Real.norm_eq_abs, show F t = _ from rfl, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
    calc
      _ ≤ (K * t / Real.log t ^ 2) / t ^ 2 := div_le_div_of_nonneg_right (hA t ht) (sq_nonneg _)
      _ = _ := by field_simp [ht0.ne']
  have hFX : IntegrableOn F (Ioi X) := by
    refine ((integrableOn_inv_div_log_sq_Ioi hX).const_mul K).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hB ht.le
  let W (t : ℝ) := partialSum (fun n => c n / n) t
  refine ⟨W X - partialSum c X / X + ∫ t in Ioi X, F t, fun x hx => ?_⟩
  have hx1 := hX.trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hFx := hFX.mono_set (Ioi_subset_Ioi hx)
  have hsplit : (∫ t in Ioi X, F t) = (∫ t in Set.Ioc X x, F t) + ∫ t in Ioi x, F t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hFX.mono_set Ioc_subset_Ioi_self) hFx]
  have he := partialSum_div_sub_eq_integral c (zero_lt_one.trans hX) hx
  change W x - W X = _ - _ + ∫ t in Set.Ioc X x, F t at he
  have he' : W x - (W X - partialSum c X / X + ∫ t in Ioi X, F t) =
      partialSum c x / x - ∫ t in Ioi x, F t := by rw [hsplit]; linarith only [he]
  change |W x - _| ≤ _
  rw [he']
  apply (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    exact (hA x hx).trans_eq (by ring)
  · calc
      _ ≤ ∫ t in Ioi x, ‖F t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi x, K * (t⁻¹ / Real.log t ^ 2) :=
        setIntegral_mono_on hFx.norm ((integrableOn_inv_div_log_sq_Ioi hx1).const_mul K)
          measurableSet_Ioi fun t ht => hB (hx.trans ht.le)
      _ = _ := by rw [integral_const_mul, integral_inv_div_log_sq_Ioi hx1, div_eq_mul_inv]

/-- Harmonic weighting of any discrepancy of order x/log²x yields a constant
with an error of order 1/log x. -/
theorem exists_partialSum_div_sub_isBigO_inv_log (c : ℕ → ℝ)
    (hA : partialSum c =O[atTop] (fun t : ℝ => t / Real.log t ^ 2)) :
    ∃ M : ℝ, (fun x : ℝ => partialSum (fun n => c n / n) x - M)
      =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) := by
  obtain ⟨K, hK, h⟩ := hA.exists_pos
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h.bound
  let X := max Y (Real.exp 1)
  have hX : 1 < X := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le (le_max_right ..)
  obtain ⟨M, hM⟩ := exists_partialSum_div_sub_le_of_log_sq c hX (K := K) (by
    intro t ht
    have ht0 := (zero_lt_one.trans hX).trans_le ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0.le (sq_nonneg _)), mul_div_assoc] using
      hY t ((le_max_left ..).trans ht))
  refine ⟨M, isBigO_iff.mpr ⟨2 * K, ?_⟩⟩
  filter_upwards [eventually_ge_atTop X] with t ht
  have ht0 := (zero_lt_one.trans hX).trans_le ht
  have htlog := (Real.le_log_iff_exp_le ht0).mpr ((le_max_right ..).trans ht : Real.exp 1 ≤ t)
  have hlog : 0 < Real.log t := by linarith
  have hsmall : K / Real.log t ^ 2 ≤ K / Real.log t :=
    div_le_div_of_nonneg_left hK.le hlog (by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hlog.le)]
  calc
    _ ≤ K / Real.log t ^ 2 + K / Real.log t := hM t ht
    _ ≤ K / Real.log t + K / Real.log t := add_le_add hsmall le_rfl
    _ = _ := by ring

end AnalyticNumberTheory.AnalyticTools.Summation
