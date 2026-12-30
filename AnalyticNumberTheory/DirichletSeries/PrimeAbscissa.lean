import AnalyticNumberTheory.DirichletSeries.LocalAbsoluteConvergence

/-! # The contribution of prime powers to the absolute abscissa -/

noncomputable section
open Complex Nat
namespace AnalyticNumberTheory.DirichletSeries

/-- The supremum of the thresholds of the nontrivial local geometric series.
It is negative infinity when every prime coefficient is zero. -/
def primePowerAbscissa (f : ℕ → ℂ) : EReal :=
  ⨆ p : {p : ℕ // p.Prime ∧ f p ≠ 0},
    ((Real.log ‖f p.val‖ / Real.log (p.val : ℝ) : ℝ) : EReal)

variable {f : ℕ → ℂ} {s : ℂ} {p : ℕ}

/-- The abscissa of a single nontrivial geometric Euler factor. -/
theorem norm_term_prime_lt_one_iff (hp : p.Prime) (hne : f p ≠ 0) :
    ‖LSeries.term f s p‖ < 1 ↔ Real.log ‖f p‖ / Real.log p < s.re := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [LSeries.norm_term_eq,ite_eq_right hp.ne_zero,div_lt_one (by positivity),
    Real.rpow_def_of_pos (by positivity),← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hne),
    div_lt_iff₀ (Real.log_pos h),mul_comm _ s.re]

/-- Every nontrivial prime coefficient contributes a lower bound. -/
theorem le_primePowerAbscissa (hp : p.Prime) (hne : f p ≠ 0) :
    ((Real.log ‖f p‖ / Real.log p : ℝ) : EReal) ≤ primePowerAbscissa f := by
  unfold primePowerAbscissa
  exact le_iSup_of_le ⟨p,hp,hne⟩ le_rfl

/-- Strictly to the right of the supremum, every local ratio has modulus below one. -/
theorem norm_term_prime_lt_one_of_primePowerAbscissa_lt
    (h : primePowerAbscissa f < s.re) (p : ℕ) (hp : p.Prime) :
    ‖LSeries.term f s p‖ < 1 := by
  by_cases hz : f p = 0
  · simp [LSeries.norm_term_eq,hz]
  rw [norm_term_prime_lt_one_iff hp hz,← EReal.coe_lt_coe_iff]
  exact lt_of_le_of_lt (le_primePowerAbscissa hp hz) h

/-- Each prime power subseries gives a lower bound for the absolute abscissa. -/
theorem IsCompletelyMultiplicative.primePowerAbscissa_le (hf : IsCompletelyMultiplicative f) :
    primePowerAbscissa f ≤ LSeries.abscissaOfAbsConv f := by
  refine iSup_le fun p => EReal.le_of_forall_lt_iff_le.mp fun σ hσ => ?_
  have hs := LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := f) (s := (σ:ℂ)) hσ
  exact EReal.coe_le_coe_iff.mpr
    ((norm_term_prime_lt_one_iff p.property.1 p.property.2).mp
      (hf.norm_term_prime_lt_one hs p.property.1)).le

/-- The absolute abscissa is the larger of the squarefree abscissa and
the supremum of the individual prime power thresholds. -/
theorem IsCompletelyMultiplicative.abscissaOfAbsConv_eq_max (hf : IsCompletelyMultiplicative f) :
    LSeries.abscissaOfAbsConv f =
      max (LSeries.abscissaOfAbsConv (moebiusTwist f)) (primePowerAbscissa f) := by
  refine le_antisymm ?_ (max_le (abscissaOfAbsConv_moebiusTwist_le f) hf.primePowerAbscissa_le)
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
  intro σ hσ
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hσ
  exact hf.summable_of_moebiusTwist (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha)
    (norm_term_prime_lt_one_of_primePowerAbscissa_lt hb)

/-- Exact criterion for preservation of the absolute abscissa by the Möbius twist. -/
theorem IsCompletelyMultiplicative.abscissaOfAbsConv_moebiusTwist_eq_iff
    (hf : IsCompletelyMultiplicative f) :
    LSeries.abscissaOfAbsConv (moebiusTwist f) = LSeries.abscissaOfAbsConv f ↔
      primePowerAbscissa f ≤ LSeries.abscissaOfAbsConv (moebiusTwist f) := by
  rw [hf.abscissaOfAbsConv_eq_max,eq_comm,max_eq_left_iff]

end AnalyticNumberTheory.DirichletSeries
