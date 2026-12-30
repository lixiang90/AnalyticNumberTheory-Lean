import AnalyticNumberTheory.DirichletSeries.AbscissaExamples
import AnalyticNumberTheory.DirichletSeries.AbscissaCriteria

/-! # Factorial coefficients and reciprocal convergence obstructions -/

noncomputable section
open Complex Filter
open scoped Topology Nat
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a b : ℕ → ℂ} {s : ℂ}

/-- Two series with eventually reciprocal coefficients cannot converge in
order at opposite points: the products of their terms would tend to both
zero and one. -/
theorem ConvergesAt.not_reciprocal_neg (hc : F.ConvergesAt a s)
    (hab : ∀ᶠ n in atTop, a n * b n = 1) : ¬ F.ConvergesAt b (-s) := by
  intro hd
  have ht := hc.tendsto_term_zero.mul hd.tendsto_term_zero
  have he : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 (0*0:ℂ)) := by
    apply ht.congr'
    filter_upwards [hab] with n hn
    rw [mul_mul_mul_comm,hn,← Complex.exp_add,neg_neg,neg_mul,neg_add_cancel,exp_zero,one_mul]
  exact one_ne_zero (by simpa only [mul_zero] using tendsto_nhds_unique tendsto_const_nhds he)

/-- For logarithmic frequencies, the reciprocal factorial dominates the
exponential weight of any fixed complex parameter. -/
theorem logarithmic_absConvergesAt_inv_factorial (s : ℂ) :
    logarithmic.AbsConvergesAt (fun n => ((n+1)!:ℂ)⁻¹) s := by
  rw [absConvergesAt_iff]
  have ht := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (Real.exp |s.re|))
  refine ht.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  rw [norm_inv, norm_natCast, ← Real.exp_nat_mul, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [mul_comm _ |s.re|]
  apply mul_le_mul (neg_le_abs s.re) _ (logarithmic.nonneg n) (abs_nonneg _)
  exact (Real.log_le_sub_one_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ))).trans
    (sub_le_self _ zero_le_one)

/-- The ordinary series with coefficients 1/n! converges absolutely everywhere. -/
theorem reciprocal_factorial_abscissae :
    abscissaOfConvergence (fun n => (n ! : ℂ)⁻¹) = ⊥ ∧
    LSeries.abscissaOfAbsConv (fun n => (n ! : ℂ)⁻¹) = ⊥ := by
  rw [← logarithmic_abscissa, ← logarithmic_absoluteAbscissa,
    abscissa_eq_bot_iff,absoluteAbscissa_eq_bot_iff]
  exact ⟨fun s => (logarithmic_absConvergesAt_inv_factorial s).convergesAt,
    logarithmic_absConvergesAt_inv_factorial⟩

/-- The ordinary series with coefficients n! converges nowhere, even in order. -/
theorem factorial_abscissae :
    abscissaOfConvergence (fun n => (n ! : ℂ)) = ⊤ ∧
    LSeries.abscissaOfAbsConv (fun n => (n ! : ℂ)) = ⊤ := by
  rw [← logarithmic_abscissa, ← logarithmic_absoluteAbscissa,
    abscissa_eq_top_iff,absoluteAbscissa_eq_top_iff]
  have hd (s : ℂ) : ¬ logarithmic.ConvergesAt (fun n => ((n+1)!:ℂ)) s := by
    intro hc
    exact hc.not_reciprocal_neg (Eventually.of_forall fun n => mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n+1)) : ((n+1)!:ℂ) ≠ 0))
      (logarithmic_absConvergesAt_inv_factorial (-s)).convergesAt
  exact ⟨hd,fun s h => hd s h.convergesAt⟩

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
