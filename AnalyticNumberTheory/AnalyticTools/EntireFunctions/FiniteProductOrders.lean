import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Constructions

/-! # Multiplicities of zeros in finite analytic products -/

open Finset
open scoped Classical

namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {K ι : Type*} [NontriviallyNormedField K]

/-- The order of a finite product at a common point is the sum of the analytic orders of its factors. -/
theorem analyticOrderAt_finset_prod (S : Finset ι) (F : ι → K → K) (z : K)
    (h : ∀ i ∈ S, AnalyticAt K (F i) z) :
    analyticOrderAt (fun w => ∏ i ∈ S, F i w) z = ∑ i ∈ S, analyticOrderAt (F i) z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, AnalyticAt K (F j) z := fun j hj => h j (mem_insert_of_mem hj)
    simp only [prod_insert hi, sum_insert hi]
    rw [analyticOrderAt_fun_mul (h i (mem_insert_self ..)) (S.analyticAt_fun_prod hS), ih hS]

/-- If every vanishing factor has a simple zero, the product order counts these factors. -/
theorem analyticOrderAt_finset_prod_simple (S : Finset ι) (F : ι → K → K) (z : K)
    (h : ∀ i ∈ S, AnalyticAt K (F i) z)
    (hs : ∀ i ∈ S, F i z = 0 → analyticOrderAt (F i) z = 1) :
    analyticOrderAt (fun w => ∏ i ∈ S, F i w) z = ((S.filter fun i => F i z = 0).card : ℕ∞) := by
  rw [analyticOrderAt_finset_prod S F z h, ← Finset.sum_boole]
  apply sum_congr rfl
  intro i hi
  split_ifs with he
  · exact hs i hi he
  · exact (h i hi).analyticOrderAt_eq_zero.mpr he

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
