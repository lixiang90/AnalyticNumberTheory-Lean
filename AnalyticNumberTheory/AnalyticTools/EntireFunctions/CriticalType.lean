import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CanonicalGenus
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteType

/-! # The critical inverse-power series and finite type of a canonical product -/

noncomputable section
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {a : ℕ → ℂ}

/-- Convergence at the critical exponent of an infinite sequence forces positivity
of this exponent, since the series at exponent zero consists of ones. -/
theorem convergenceExponent_pos_of_summable
    (h : Summable (fun n => ‖a n‖ ^ (-convergenceExponent a))) : 0 < convergenceExponent a := by
  refine (convergenceExponent_nonneg a).lt_of_ne ?_
  intro he
  have h1 : Summable (fun _ : ℕ => (1:ℝ)) := by simpa [← he] using h
  exact Set.infinite_univ (Set.Finite.of_summable_const zero_lt_one h1)

/-- Convergence of the critical inverse-power series gives a finite-type bound at
the exact exponent of the canonical product of least genus. -/
theorem entireFiniteType_canonicalProduct_of_summable (ha : ∀ n, a n ≠ 0)
    (h : Summable (fun n => ‖a n‖ ^ (-convergenceExponent a))) :
    EntireFiniteType (canonicalProduct a (canonicalGenus a)) (convergenceExponent a) := by
  have hp := convergenceExponent_pos_of_summable h
  have hf : HasFiniteConvergenceExponent a := ⟨_,hp,h⟩
  have hi := convergenceExponent_mem_genus_Icc ha hf
  obtain ⟨C,hC,hb⟩ := norm_canonicalProduct_le_exp ha hp hi.1 hi.2 h
  refine ⟨differentiable_canonicalProduct ha (summable_canonicalGenus ha hf),
    C * (∑' n, ‖a n‖ ^ (-convergenceExponent a)),?_,fun z _ => hb z⟩
  exact mul_nonneg hC.le (tsum_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))

/-- If a canonical product is not of finite type at its exact order, the critical
series of inverse powers diverges. -/
theorem not_summable_of_not_finiteType_canonicalProduct (ha : ∀ n, a n ≠ 0)
    (hf : HasFiniteConvergenceExponent a)
    (ht : ¬ EntireFiniteType (canonicalProduct a (canonicalGenus a))
      (exactOrder (canonicalProduct a (canonicalGenus a)))) :
    ¬ Summable (fun n => ‖a n‖ ^ (-convergenceExponent a)) := by
  rw [exactOrder_canonicalProduct_minimal ha hf] at ht
  exact fun h => ht (entireFiniteType_canonicalProduct_of_summable ha h)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
