import AnalyticNumberTheory.DirichletSeries.VerticalOrder

/-! # All derivatives of a finite Dirichlet polynomial -/

noncomputable section

open Complex Finset

namespace AnalyticNumberTheory.DirichletSeries

/-- The derivative of a finite Dirichlet polynomial inserts the multiplier −log n. -/
theorem hasDerivAt_dirichletPoly (a : ℕ → ℂ) (M : ℕ) (s : ℂ) :
    HasDerivAt (dirichletPoly a M) (dirichletPoly (fun n => -Complex.log n*a n) M s) s := by
  simp_rw [show dirichletPoly a M = fun z => dirichletPartialSum a z M from
    funext fun z => dirichletPoly_eq_dirichletPartialSum a M z, dirichletPoly_eq_dirichletPartialSum]
  exact hasDerivAt_dirichletPartialSum a M s

/-- The kth derivative of a finite Dirichlet polynomial multiplies the nth coefficient by (−log n)^k. -/
theorem iteratedDeriv_dirichletPoly (k : ℕ) (a : ℕ → ℂ) (M : ℕ) :
    iteratedDeriv k (dirichletPoly a M) = dirichletPoly (fun n => (-Complex.log n)^k*a n) M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [(hasDerivAt_dirichletPoly _ M s).deriv]
    have he (n : ℕ) : -Complex.log n*((-Complex.log n)^k*a n) = (-Complex.log n)^(k+1)*a n := by
      rw [pow_succ]
      ring
    simp only [he]

/-- For coefficients in the unit disk, each derivative costs at most a power of log(M+1) over the absolute power sum. -/
theorem norm_iteratedDeriv_dirichletPoly_le (k : ℕ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (M : ℕ) (s : ℂ) :
    ‖iteratedDeriv k (dirichletPoly a M) s‖ ≤
      (Real.log ((M+1 : ℕ) : ℝ))^k * ∑ n ∈ Icc 1 M, (n : ℝ)^(-s.re) := by
  rw [iteratedDeriv_dirichletPoly, dirichletPoly, mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  have hlog : Real.log n ≤ Real.log ((M+1 : ℕ) : ℝ) := Real.log_le_log
    (Nat.cast_pos.mpr hn0) (by exact_mod_cast (mem_Icc.mp hn).2.trans (Nat.le_succ M))
  have hnlog : ‖Complex.log n‖ = Real.log n := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, hnlog, Complex.norm_natCast_cpow_of_pos hn0, neg_re]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact (mul_le_of_le_one_right (pow_nonneg (Real.log_natCast_nonneg n) _) (ha n)).trans
    (pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog k)

end AnalyticNumberTheory.DirichletSeries
