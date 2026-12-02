import AnalyticNumberTheory.DirichletLFunctions.PolyaHigherDerivatives

/-! # The logarithm-weighted polynomial approximation to an L-function derivative -/

noncomputable section

open Complex
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Differentiating a finite Dirichlet polynomial inserts the negative logarithm. -/
theorem deriv_dirichletPoly_eq_log_weight (a : ℕ → ℂ) (M : ℕ) (s : ℂ) :
    deriv (dirichletPoly a M) s = dirichletPoly (fun n => -Complex.log n * a n) M s :=
  (hasDerivAt_dirichletPoly a M s).deriv

/-- On the critical line, if M+1 ≥ q(1+‖s‖), the derivative truncation error costs one logarithm. -/
theorem norm_deriv_LFunction_sub_polynomial_critical {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : s.re = 1/2) {M : ℕ}
    (hM : (q : ℝ) * (1+‖s‖) ≤ ((M+1 : ℕ) : ℝ)) :
    ‖deriv χ.LFunction s - deriv (dirichletPoly (fun n => χ n) M) s‖ ≤
      16 * Real.exp 1 * Real.sqrt (1+‖s‖) * Real.log q * (4 + Real.log ((M+1 : ℕ) : ℝ)) := by
  let A := ((M+1 : ℕ) : ℝ)
  let U := 1+‖s‖
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast Nat.succ_pos M
  have hU : 0 < U := by dsimp [U]; positivity
  have hscale : Real.sqrt q * Real.sqrt U ≤ Real.sqrt A := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    exact Real.sqrt_le_sqrt hM
  have hsmall : Real.sqrt q * U / Real.sqrt A ≤ Real.sqrt U := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hA))).mpr
    calc
      _ = Real.sqrt U * (Real.sqrt q * Real.sqrt U) := by
        nlinarith only [congrArg (fun v : ℝ => Real.sqrt q*v) (Real.sq_sqrt hU.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _)
  have H := norm_iteratedDeriv_LFunction_sub_polynomial_polya hq hχ hs.ge M 1
  simp only [iteratedDeriv_one, pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at H
  rw [deriv_dirichletPoly_eq_log_weight]
  apply H.trans
  change 16*Real.exp 1*Real.sqrt q*Real.log q*U*A^(-s.re)*(4+Real.log A) ≤ _
  rw [hs, Real.rpow_neg (zero_le_one.trans hA), ← Real.sqrt_eq_rpow]
  have hl := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast (by omega : 1≤q))
  have hlog := Real.log_nonneg hA
  have he := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ 16*Real.exp 1*Real.log q*(4+Real.log A) by positivity)
  convert he using 1 <;> dsimp only [U,A] <;> ring

end AnalyticNumberTheory.DirichletLFunctions
