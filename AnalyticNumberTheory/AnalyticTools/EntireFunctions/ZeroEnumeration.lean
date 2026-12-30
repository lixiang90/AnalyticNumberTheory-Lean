import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CanonicalGenus

/-! # Exponent of convergence of the nonzero zeros of an entire function -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- An enumeration of the nonzero zeros with multiplicities. Local finiteness makes
the cardinalities unambiguous, and no ordering by modulus is required. -/
structure EnumeratesNonzeroZeros (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  /-- The possible zero at the origin is kept separate. -/
  ne_zero : ∀ n, a n ≠ 0
  /-- Only finitely many indices contribute in each bounded disk. -/
  finite : ∀ R : ℝ, {n : ℕ | ‖a n‖ ≤ R}.Finite
  /-- Each nonzero point occurs exactly as many times as its analytic order. -/
  count : ∀ z ≠ 0, {n : ℕ | a n = z}.ncard = analyticOrderNatAt f z

variable {a : ℕ → ℂ} {f : ℂ → ℂ}

/-- The inverse powers of nonzero zero moduli converge above the exact order.
Any zero at the origin is removed with its full multiplicity. -/
theorem EnumeratesNonzeroZeros.summable (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) {σ : ℝ} (hσ : exactOrder f < σ) :
    Summable (fun n => ‖a n‖ ^ (-σ)) := by
  have ho := entireOrderLe_exactOrder hf
  obtain ⟨g,hg,hg₀,he,hord⟩ := exists_div_pow_entire_of_differentiable ho.1 hne 0
  have hg' : EntireOrderLe g (exactOrder f) :=
    entireOrderLe_of_eq_pow_mul (m := analyticOrderNatAt f 0) hg ho
      (fun z => by simpa using he z)
  exact summable_norm_rpow_neg_of_enumeration hg (exactOrder_nonneg _) hg' hg₀ hσ
    ha.ne_zero ha.finite (fun z hz => (ha.count z hz).trans (hord z hz).symm)

/-- The nonzero zeros of a nonzero finite-order entire function have finite
convergence exponent. -/
theorem EnumeratesNonzeroZeros.finiteExponent (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) : HasFiniteConvergenceExponent a :=
  ⟨exactOrder f + 1,add_pos_of_nonneg_of_pos (exactOrder_nonneg _) zero_lt_one,
    ha.summable hf hne (lt_add_one _)⟩

/-- The exponent of convergence of the sequence of nonzero zeros cannot exceed
the order of the function. This includes functions vanishing at zero. -/
theorem EnumeratesNonzeroZeros.exponent_le_order (ha : EnumeratesNonzeroZeros f a)
    (hf : HasFiniteOrder f) (hne : f ≠ 0) : convergenceExponent a ≤ exactOrder f := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact convergenceExponent_le (add_nonneg (exactOrder_nonneg _) hε.le)
    (ha.summable hf hne (lt_add_of_pos_right _ hε))

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
