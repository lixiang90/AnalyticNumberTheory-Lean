import AnalyticNumberTheory.DirichletSeries.MoebiusInverse
import AnalyticNumberTheory.DirichletSeries.GeometricEulerFactors

/-! # Recovering absolute convergence from the Möbius twist and local factors -/

noncomputable section
open Complex Filter Nat
open scoped ArithmeticFunction.Moebius Topology
namespace AnalyticNumberTheory.DirichletSeries

variable {f : ℕ → ℂ} {s : ℂ}

/-- At a prime the absolute values of the two local first terms agree. -/
theorem norm_term_moebiusTwist_prime (f : ℕ → ℂ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    ‖LSeries.term (moebiusTwist f) s p‖ = ‖LSeries.term f s p‖ := by
  simp [LSeries.norm_term_eq,moebiusTwist,ArithmeticFunction.moebius_apply_prime hp]

/-- Absolute convergence of the Möbius twist supplies the summable majorant
at almost all primes. Strict local inequalities control the remaining primes. -/
theorem IsCompletelyMultiplicative.summable_of_moebiusTwist (hf : IsCompletelyMultiplicative f)
    (h : LSeriesSummable (moebiusTwist f) s)
    (hp : ∀ p : ℕ, p.Prime → ‖LSeries.term f s p‖ < 1) : LSeriesSummable f s := by
  apply hf.summable_iff_primeTerms_and_local.mpr
  refine ⟨(summable_primeTerms h).congr ?_,hp⟩
  exact fun p => norm_term_moebiusTwist_prime f s p.prop

/-- Exact pointwise converse to absolute convergence of the Möbius twist. -/
theorem IsCompletelyMultiplicative.summable_iff_moebiusTwist_and_local
    (hf : IsCompletelyMultiplicative f) :
    LSeriesSummable f s ↔ LSeriesSummable (moebiusTwist f) s ∧
      ∀ p : ℕ, p.Prime → ‖LSeries.term f s p‖ < 1 :=
  ⟨fun h => ⟨LSeriesSummable_moebiusTwist h,fun _ => hf.norm_term_prime_lt_one h⟩,
    fun h => hf.summable_of_moebiusTwist h.1 h.2⟩

end AnalyticNumberTheory.DirichletSeries
