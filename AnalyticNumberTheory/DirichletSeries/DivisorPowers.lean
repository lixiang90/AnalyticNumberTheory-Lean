import AnalyticNumberTheory.DivisorProblems.OrderedFactorizations
import AnalyticNumberTheory.DirichletSeries.Operations
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Powers of completely multiplicative Dirichlet series -/

noncomputable section
open Complex Nat
open scoped LSeries.notation ArithmeticFunction.Moebius
open AnalyticNumberTheory.DivisorProblems
namespace AnalyticNumberTheory.DirichletSeries

variable {f : ℕ → ℂ} {s : ℂ}

/-- The kth convolution power of a completely multiplicative sequence
has coefficient dₖ(n) f(n). The input at zero is ignored. -/
theorem convolutionPower_eq_orderedDivisorCount (h₁ : f 1 = 1)
    (hm : ∀ m n, f (m*n) = f m * f n) (k n : ℕ) :
    (toArithmeticFunction f ^ k) n = (orderedDivisorCount k n : ℂ) * f n := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 1
    · simp [h,orderedDivisorCount,h₁]
    · simp [h,orderedDivisorCount]
  | succ k ih =>
    rw [pow_succ,ArithmeticFunction.mul_apply,orderedDivisorCount_succ,Nat.cast_sum,
      Finset.sum_mul,← Nat.sum_divisorsAntidiagonal
        (f := fun d _ => (orderedDivisorCount k d : ℂ) * f n)]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd₂ : d.2 ≠ 0 := right_ne_zero_of_mul (he.trans_ne hn)
    rw [ih,show toArithmeticFunction f d.2 = f d.2 by simp [toArithmeticFunction,hd₂],
      mul_assoc,← hm,he]

/-- Absolute convergence and value of the kth power at each point of
absolute convergence of the original series. This includes k = 0. -/
theorem LSeries_orderedDivisorCount_mul (h₁ : f 1 = 1)
    (hm : ∀ m n, f (m*n) = f m * f n) (hs : LSeriesSummable f s) (k : ℕ) :
    LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ) * f n) s ∧
      LSeries (fun n => (orderedDivisorCount k n : ℂ) * f n) s = LSeries f s ^ k := by
  have he : ∀ {n : ℕ}, n ≠ 0 → toArithmeticFunction f n = f n :=
    fun {n} hn => by simp [toArithmeticFunction,hn]
  have hc : LSeriesSummable ↗(toArithmeticFunction f) s := (LSeriesSummable_congr s he).mpr hs
  have he' : (fun n => (toArithmeticFunction f ^ k) n) =
      (fun n => (orderedDivisorCount k n : ℂ) * f n) :=
    funext (convolutionPower_eq_orderedDivisorCount h₁ hm k)
  rw [← he']
  exact ⟨LSeriesSummable_pow hc k,(LSeries_pow hc k).trans (congrArg (· ^ k) (LSeries_congr he s))⟩

/-- Every nonnegative integral power of the Riemann zeta function has
the ordered divisor counts as its Dirichlet coefficients. -/
theorem LSeries_orderedDivisorCount (hs : 1 < s.re) (k : ℕ) :
    LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ)) s ∧
      LSeries (fun n => (orderedDivisorCount k n : ℂ)) s = riemannZeta s ^ k := by
  simpa only [Pi.one_apply,mul_one,LSeries_one_eq_riemannZeta hs] using
    LSeries_orderedDivisorCount_mul (f := 1) rfl (by intros; simp)
      (LSeriesSummable_one_iff.mpr hs) k

/-- A Dirichlet character twists the coefficients of the kth zeta power
by exactly one factor of the character, independently of k. -/
theorem LSeries_orderedDivisorCount_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hs : 1 < s.re) (k : ℕ) :
    LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ) * χ n) s ∧
      LSeries (fun n => (orderedDivisorCount k n : ℂ) * χ n) s = χ.LFunction s ^ k := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact LSeries_orderedDivisorCount_mul (f := fun n => χ n) (by simp)
    (fun m n => by simp) (χ.LSeriesSummable_of_one_lt_re hs) k

/-- In the same half-plane the character-twisted Möbius series gives
the reciprocal of the L-function. -/
theorem LSeries_moebius_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (μ n : ℂ) * χ n) s = (χ.LFunction s)⁻¹ := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  apply eq_inv_of_mul_eq_one_right
  have he := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  simpa only [Pi.mul_def,mul_comm (χ _) _] using he

/-- For positive k, multiplication by dₖ cannot create new points of
absolute convergence, since dₖ(n) is at least one for all n > 0. -/
theorem summable_of_orderedDivisorCount_mul {k : ℕ} (hk : 0 < k)
    (hs : LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ) * f n) s) :
    LSeriesSummable f s := by
  rw [LSeriesSummable,← summable_norm_iff] at hs ⊢
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  apply LSeries.norm_term_le
  rw [norm_mul,Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast orderedDivisorCount_pos hk hn)

/-- For completely multiplicative coefficients every positive convolution
power preserves the precise set of absolute convergence points. -/
theorem summable_orderedDivisorCount_mul_iff (h₁ : f 1 = 1)
    (hm : ∀ m n, f (m*n) = f m * f n) {k : ℕ} (hk : 0 < k) :
    LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ) * f n) s ↔ LSeriesSummable f s :=
  ⟨summable_of_orderedDivisorCount_mul hk,fun hs =>
    (LSeries_orderedDivisorCount_mul h₁ hm hs k).1⟩

/-- Exact absolute convergence domain of the series for a positive power of zeta. -/
theorem summable_orderedDivisorCount_iff {k : ℕ} (hk : 0 < k) :
    LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ)) s ↔ 1 < s.re := by
  simpa only [Pi.one_apply,mul_one] using
    (summable_orderedDivisorCount_mul_iff (f := 1) (s := s) rfl (by intros; simp) hk).trans
      LSeriesSummable_one_iff

/-- Exact absolute convergence domain for the series of a positive power
of a character L-function, including principal and imprimitive characters. -/
theorem summable_orderedDivisorCount_character_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 0 < k) :
    LSeriesSummable (fun n => (orderedDivisorCount k n : ℂ) * χ n) s ↔ 1 < s.re :=
  (summable_orderedDivisorCount_mul_iff (f := fun n => χ n) (by simp)
    (fun m n => by simp) hk).trans (DirichletCharacter.LSeriesSummable_iff (NeZero.ne _) χ)

end AnalyticNumberTheory.DirichletSeries
