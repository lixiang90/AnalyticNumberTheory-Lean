import AnalyticNumberTheory.AnalyticTools.EntireFunctions.MinimalHadamard
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CriticalType

/-! # Finite type and convergence at the order of an entire function -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {f : ℂ → ℂ} {a : ℕ → ℂ}

/-- For an entire function of positive finite order, summability of the nonzero
zero sequence at the order of the function suffices for finite type there. -/
theorem EnumeratesNonzeroZeros.finiteType_of_summable (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) (hp : 0 < exactOrder f)
    (hs : Summable (fun n => ‖a n‖ ^ (-exactOrder f))) : EntireFiniteType f (exactOrder f) := by
  have hfin := ha.finiteExponent hf hne
  have hc : EntireFiniteType (canonicalProduct a (canonicalGenus a)) (exactOrder f) := by
    rcases (ha.exponent_le_order hf hne).eq_or_lt with he|hlt
    · rw [← he] at hs ⊢
      exact entireFiniteType_canonicalProduct_of_summable ha.ne_zero hs
    · exact (entireOrderLe_canonicalProduct_convergenceExponent ha.ne_zero
        (summable_canonicalGenus ha.ne_zero hfin)
        (convergenceExponent_mem_genus_Icc ha.ne_zero hfin).1).finiteType_of_lt hlt hp.le
  obtain ⟨Q,hQ,he⟩ := ha.minimal_factorization hf hne
  have hm := (entireOrderLe_pow (analyticOrderNatAt f 0)).finiteType_of_lt hp hp.le
  have hq := (entireFiniteType_exp_polynomial Q).mono ((Nat.cast_le.mpr hQ).trans
    (Nat.floor_le (exactOrder_nonneg _)))
  have hpref := (hm.mul hq).mul hc
  rw [← funext he] at hpref
  exact hpref

/-- A gap between order and convergence exponent forces finite type at the
exact order. The gap itself guarantees positivity. -/
theorem EnumeratesNonzeroZeros.finiteType_of_lt (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) (h : convergenceExponent a < exactOrder f) :
    EntireFiniteType f (exactOrder f) :=
  ha.finiteType_of_summable hf hne ((convergenceExponent_nonneg a).trans_lt h)
    (summable_norm_rpow_neg_of_convergenceExponent_lt ha.ne_zero (ha.finiteExponent hf hne) h)

/-- If finite type fails at positive order, the zero sequence has that same
convergence exponent and its critical inverse-power series diverges. -/
theorem EnumeratesNonzeroZeros.of_not_finiteType (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) (hp : 0 < exactOrder f)
    (ht : ¬ EntireFiniteType f (exactOrder f)) :
    convergenceExponent a = exactOrder f ∧
      ¬ Summable (fun n => ‖a n‖ ^ (-convergenceExponent a)) := by
  have he := (ha.exponent_le_order hf hne).eq_or_lt.resolve_right
    (fun h => ht (ha.finiteType_of_lt hf hne h))
  refine ⟨he,?_⟩
  rw [he]
  exact fun h => ht (ha.finiteType_of_summable hf hne hp h)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
