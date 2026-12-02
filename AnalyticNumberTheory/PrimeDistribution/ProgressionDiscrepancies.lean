import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovSmallConductors
import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola

/-! # Fixed-modulus discrepancies in weighted prime counts

Subtracting the mean over reduced classes cancels the common main term of
the prime number theorem. Both prime counts and logarithmically weighted
counts have a discrepancy of order x/log²x at fixed modulus.
-/

noncomputable section

open Finset Filter Asymptotics
open AnalyticNumberTheory.DivisorProblems
open scoped Topology

namespace AnalyticNumberTheory.PrimeDistribution

/-- A real-weighted prime sum in a single congruence class. -/
def primeClassSum (W : ℕ → ℝ) (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with n.Prime ∧ n ≡ a [MOD q], W n

/-- Coefficients of a prime-class sum minus its all-prime mean. -/
def centeredPrimeCoeff (W : ℕ → ℝ) (q a n : ℕ) : ℝ :=
  (if n.Prime ∧ n ≡ a [MOD q] then W n else 0) -
  (if n.Prime then W n else 0) / q.totient

/-- The partial sums of the centered coefficients subtract the all-prime sum divided by φ(q). -/
theorem partialSum_centeredPrimeCoeff (W : ℕ → ℝ) (x : ℝ) (q a : ℕ) :
    partialSum (centeredPrimeCoeff W q a) x =
      primeClassSum W x q a - primeClassSum W x 1 0 / q.totient := by
  simp only [partialSum, centeredPrimeCoeff, primeClassSum, sum_filter, sum_sub_distrib,
    sum_div, Nat.modEq_one, and_true]

/-- With unit weight the prime-class sum counts the primes in the progression. -/
theorem primeClassSum_one (x : ℝ) (q a : ℕ) :
    primeClassSum (fun _ => 1) x q a = piAP x q a := by
  simp [primeClassSum, piAP, primeCountingAP]

/-- With logarithmic weights the prime-class sum is the first Chebyshev function. -/
theorem primeClassSum_log (x : ℝ) (q a : ℕ) :
    primeClassSum (fun n => Real.log n) x q a = thetaAP x q a := rfl

private theorem centered_of_exponential_bound (F : ℝ → ℕ → ℕ → ℝ) (M : ℝ → ℝ)
    (hF : ∃ C > 0, ∃ γ > 0, ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q →
      (q : ℝ) ≤ Real.log x → a.Coprime q →
      |F x q a - M x / q.totient| ≤ C * x * Real.exp (-γ * Real.sqrt (Real.log x)))
    {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x => F x q a - F x 1 0 / q.totient) =O[atTop] (fun x : ℝ => x / Real.log x ^ 2) := by
  obtain ⟨C, hC, γ, hγ, h⟩ := hF
  obtain ⟨K, hK, hk⟩ := log_rpow_mul_exp_neg_sqrt_log_le 2 hγ
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  refine isBigO_iff.mpr ⟨2*C*K, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (q : ℝ)]
    with x hx hlog
  have hx0 : 0 < x := by linarith
  have hlog1 := hq.trans hlog
  have hboth := h x q a hx (NeZero.pos q) hlog ha
  have hbase : |F x 1 0 - M x| ≤ C * x * Real.exp (-γ * Real.sqrt (Real.log x)) := by
    simpa using h x 1 0 hx (by decide) (by simpa using hlog1) (by decide)
  have hsave := hk hlog1
  rw [Real.rpow_two] at hsave
  have hlogpos : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx0.le (sq_nonneg _))]
  calc
    _ = |(F x q a - M x / q.totient) - (F x 1 0 - M x) / q.totient| := by congr 1; ring
    _ ≤ |F x q a - M x / q.totient| + |(F x 1 0 - M x) / q.totient| := abs_sub _ _
    _ ≤ C*x*Real.exp (-γ * Real.sqrt (Real.log x)) + C*x*Real.exp (-γ * Real.sqrt (Real.log x)) := by
      apply add_le_add hboth
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg q.totient : 0 ≤ (q.totient : ℝ))]
      exact (div_le_self (abs_nonneg _) hφ).trans hbase
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hlogpos)]
      nlinarith only [mul_le_mul_of_nonneg_left hsave (mul_nonneg hC.le hx0.le)]

/-- Fixed-modulus discrepancy bound for the number of primes. -/
theorem centeredPrimeCoeff_count_isBigO {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    partialSum (centeredPrimeCoeff (fun _ => 1) q a) =O[atTop]
      (fun x : ℝ => x / Real.log x ^ 2) := by
  simpa only [funext (fun x => partialSum_centeredPrimeCoeff (fun _ => 1) x q a), primeClassSum_one] using
    centered_of_exponential_bound piAP logIntegral (by
      simpa only [Real.rpow_one] using siegelWalfisz_piAP_sub_logIntegral siegelWalfisz 1 zero_le_one) ha

/-- Fixed-modulus discrepancy bound for the logarithmically weighted primes. -/
theorem centeredPrimeCoeff_log_isBigO {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    partialSum (centeredPrimeCoeff (fun n => Real.log n) q a) =O[atTop]
      (fun x : ℝ => x / Real.log x ^ 2) := by
  simpa only [funext (fun x => partialSum_centeredPrimeCoeff (fun n => Real.log n) x q a), primeClassSum_log] using
    centered_of_exponential_bound thetaAP id (by
      simpa only [Real.rpow_one, id_eq] using siegelWalfisz_thetaAP siegelWalfisz 1 zero_le_one) ha

end AnalyticNumberTheory.PrimeDistribution
