import AnalyticNumberTheory.PrimeDistribution.TwistedMidpointPerron
import AnalyticNumberTheory.PrimeDistribution.SymmetricExplicitFormula
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Midpoint Chebyshev sums and the prime powers omitted on changing level -/

noncomputable section

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.PrimeDistribution

/-- The character factors out of the real midpoint weight at every summand. -/
theorem midpointPsiChar_eq_weighted_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    midpointPsiChar x χ = ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((endpointWeight (1/2) x n * Λ n : ℝ) : ℂ) := by
  unfold midpointPsiChar midpointPartialSum
  apply sum_congr rfl
  intro n _
  by_cases he : (n : ℝ) = x <;> simp [endpointWeight,he]
  ring

/-- The finite midpoint-weighted sum over prime powers whose underlying prime divides q.
The von Mangoldt factor makes every other summand vanish. -/
def omittedMidpointPrimePowers (x : ℝ) (q : ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with ¬n.Coprime q, a n * ((endpointWeight (1/2) x n * Λ n : ℝ) : ℂ)

/-- Passing from any character to its inducing primitive character removes exactly the
displayed finite Euler-prime contribution, including the correct mass at a jump. -/
theorem midpointPsiChar_eq_primitive_sub {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) :
    midpointPsiChar x χ = midpointPsiChar x χ.primitiveCharacter -
      omittedMidpointPrimePowers x q (fun n => χ.primitiveCharacter n) := by
  classical
  rw [midpointPsiChar_eq_weighted_sum,midpointPsiChar_eq_weighted_sum,omittedMidpointPrimePowers,
    sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime q
  · have he := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (Nat.isCoprime_iff_coprime.mpr h)
    simp [h,show χ.primitiveCharacter n = χ n by simpa using he]
  · have he : χ n = 0 := not_ne_iff.mp (fun hz => h ((char_nat_ne_zero_iff_coprime χ n).mp hz))
    simp [h,he]

/-- The principal-character midpoint sum is the ordinary real midpoint Chebyshev sum
minus the powers of the primes dividing the modulus. -/
theorem midpointPsiChar_one_eq_midpointPsi_sub (x : ℝ) (q : ℕ) :
    midpointPsiChar x (1 : DirichletCharacter ℂ q) =
      (midpointPsi x : ℂ)-omittedMidpointPrimePowers x q (fun _ => 1) := by
  classical
  rw [midpointPsiChar_eq_weighted_sum,midpointPsi,Complex.ofReal_sum,omittedMidpointPrimePowers,
    sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime q
  · simp [h,MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)]
  · have hnu : ¬IsUnit (n : ZMod q) := fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu)
    simp [h,MulChar.map_nonunit _ hnu]

/-- With coefficients bounded by one the omitted Euler-prime sum is at most
(log q/log 2) log x, uniformly in the cutoff including prime-power endpoints. -/
theorem norm_omittedMidpointPrimePowers_le {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖omittedMidpointPrimePowers x q a‖ ≤ (Real.log q / Real.log 2)*Real.log x := by
  classical
  let S := (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Coprime q)
  have hr : 0 ≤ ∑ n ∈ S,Λ n := sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hall : (∑ n ∈ S,Λ n) ≤ (Real.log q / Real.log 2)*Real.log x := by
    have H := norm_psi_sub_psiChar_one_le hx hq
    rw [psiChar_one_eq_psi_sub,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr] at H
    exact H
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (g:=fun n => Λ n) ?_).trans hall
  intro n _
  have hw : 0 ≤ endpointWeight (1/2) x n ∧ endpointWeight (1/2) x n ≤ 1 := by
    unfold endpointWeight
    split <;> norm_num
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.1 ArithmeticFunction.vonMangoldt_nonneg)]
  exact (mul_le_of_le_one_left (mul_nonneg hw.1 ArithmeticFunction.vonMangoldt_nonneg) (ha n)).trans
    (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hw.2)

end AnalyticNumberTheory.PrimeDistribution
