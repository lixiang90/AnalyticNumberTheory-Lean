import AnalyticNumberTheory.DirichletSeries.GeometricEulerFactors
import AnalyticNumberTheory.DirichletSeries.EulerLogarithm
import Mathlib.Analysis.PSeries

/-! # Sharp convergence of the logarithm of an Euler product -/

noncomputable section
open Complex Nat
open scoped ArithmeticFunction.vonMangoldt LSeries.notation
namespace AnalyticNumberTheory.DirichletSeries

variable {f : ℕ → ℂ} {s : ℂ} {p : ℕ}

/-- The von Mangoldt weight at positive prime powers is bounded below by log 2. -/
theorem norm_term_le_mangoldtTwist_prime_pow (f : ℕ → ℂ) (s : ℂ)
    (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    Real.log 2 * ‖LSeries.term f s (p^k)‖ ≤ ‖LSeries.term (mangoldtTwist f) s (p^k)‖ := by
  have hlog : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hne := pow_ne_zero k hp.ne_zero
  rw [LSeries.term_of_ne_zero hne,LSeries.term_of_ne_zero hne,mangoldtTwist,
    ArithmeticFunction.vonMangoldt_apply_pow hk,ArithmeticFunction.vonMangoldt_apply_prime hp,
    norm_div,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    mul_comm ‖f _‖,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

/-- For multiplicative coefficients the von Mangoldt series detects
absolute convergence of the original Dirichlet series at the same point. -/
theorem summable_of_mangoldtTwist {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative)
    (hs : LSeriesSummable (mangoldtTwist ↗a) s) : LSeriesSummable ↗a s := by
  apply (summable_iff_primePowerTerms ha).mpr
  refine ((summable_primePowerTerms hs).div_const (Real.log 2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun q => ?_
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)),mul_comm]
  exact norm_term_le_mangoldtTwist_prime_pow _ _ q.1.prop (Nat.succ_ne_zero _)

/-- The von Mangoldt twist of any multiplicative function has exactly the
original absolute abscissa. -/
theorem abscissaOfAbsConv_mangoldtTwist {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) :
    LSeries.abscissaOfAbsConv (mangoldtTwist ↗a) = LSeries.abscissaOfAbsConv ↗a := by
  refine le_antisymm (abscissaOfAbsConv_mangoldtTwist_le _) ?_
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
  exact fun _ h => summable_of_mangoldtTwist ha (LSeriesSummable_of_abscissaOfAbsConv_lt_re h)

/-- The Euler logarithm of a completely multiplicative sequence has
the same absolute abscissa as the original series. -/
theorem IsCompletelyMultiplicative.abscissaOfAbsConv_eulerLog (hf : IsCompletelyMultiplicative f) :
    LSeries.abscissaOfAbsConv (divLog (mangoldtTwist f)) = LSeries.abscissaOfAbsConv f := by
  rw [abscissaOfAbsConv_divLog]
  have he : (fun n => hf.toArithmeticFunction n) = f := rfl
  have h := abscissaOfAbsConv_mangoldtTwist (a := hf.toArithmeticFunction) hf.isMultiplicative
  rw [he] at h
  exact h

/-- The absolute term of the local logarithm at the kth positive prime power. -/
theorem IsCompletelyMultiplicative.norm_term_eulerLog_prime_pow
    (hf : IsCompletelyMultiplicative f) (s : ℂ) (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    ‖LSeries.term (divLog (mangoldtTwist f)) s (p^k)‖ = ‖LSeries.term f s p‖^k / (k:ℝ) := by
  have hne := pow_ne_zero k hp.ne_zero
  have he : LSeries.term (divLog (mangoldtTwist f)) s (p^k) =
      LSeries.term f s (p^k) / (k:ℂ) := by
    rw [LSeries.term_of_ne_zero hne,LSeries.term_of_ne_zero hne,
      divLog_mangoldtTwist_prime_pow f hp hk]
    exact div_right_comm _ _ _
  rw [he,norm_div,hf.term_pow s p k,norm_pow,Complex.norm_natCast]

/-- Even the local logarithmic series forces strict convergence of its
geometric factor, since the harmonic series diverges at ratio one. -/
theorem IsCompletelyMultiplicative.norm_term_prime_lt_one_of_eulerLog
    (hf : IsCompletelyMultiplicative f) (hs : LSeriesSummable (divLog (mangoldtTwist f)) s)
    (hp : p.Prime) : ‖LSeries.term f s p‖ < 1 := by
  by_contra! h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine ((summable_primePowerTerms hs).prod_factor ⟨p,hp⟩).of_nonneg_of_le
    (fun _ => by positivity) fun k => ?_
  change 1 / ((k+1:ℕ):ℝ) ≤ ‖LSeries.term (divLog (mangoldtTwist f)) s (p^(k+1))‖
  rw [hf.norm_term_eulerLog_prime_pow s hp (Nat.succ_ne_zero _)]
  exact div_le_div_of_nonneg_right (one_le_pow₀ h) (by positivity)

/-- The original series and its Euler logarithm converge absolutely at
exactly the same points, including on the boundary line. -/
theorem IsCompletelyMultiplicative.summable_eulerLog_iff (hf : IsCompletelyMultiplicative f) :
    LSeriesSummable (divLog (mangoldtTwist f)) s ↔ LSeriesSummable f s := by
  refine ⟨fun hs => ?_,summable_eulerLog⟩
  apply hf.summable_iff_primeTerms_and_local.mpr
  refine ⟨(summable_primeTerms hs).congr ?_,fun _ => hf.norm_term_prime_lt_one_of_eulerLog hs⟩
  intro p
  simpa using hf.norm_term_eulerLog_prime_pow s p.prop (by decide : (1:ℕ) ≠ 0)

end AnalyticNumberTheory.DirichletSeries
