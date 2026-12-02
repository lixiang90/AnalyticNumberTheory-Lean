import AnalyticNumberTheory.AnalyticTools.Summation.ReciprocalMean
import AnalyticNumberTheory.PrimeDistribution.ProgressionDiscrepancies
import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! # Mertens' theorems in a reduced residue class

Centering a residue class by the all-prime sum removes its prime-number-theorem
main term. Harmonic weighting then gives a limiting correction for each fixed
class, and the ordinary Mertens estimates supply the universal logarithms.
-/

noncomputable section

open Filter Finset Asymptotics
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.AnalyticTools.Summation
open scoped Topology

namespace AnalyticNumberTheory.PrimeDistribution

/-- The sum over the unique class modulo one is the sum over all primes. -/
theorem primeClassSum_all (W : ℕ → ℝ) (x : ℝ) :
    primeClassSum W x 1 0 = ∑ n ∈ Nat.primesLE ⌊x⌋₊, W n := by
  simp only [primeClassSum, Nat.modEq_one, and_true, Nat.primesLE_eq_filter_Icc_one]

/-- Harmonic weighting commutes with subtracting the mean over the reduced classes. -/
theorem partialSum_centeredPrimeCoeff_div (W : ℕ → ℝ) (x : ℝ) (q a : ℕ) :
    partialSum (fun n => centeredPrimeCoeff W q a n / n) x =
      primeClassSum (fun n => W n / n) x q a - (∑ n ∈ Nat.primesLE ⌊x⌋₊, W n / n) / q.totient := by
  have he (n : ℕ) : centeredPrimeCoeff W q a n / n = centeredPrimeCoeff (fun n => W n / n) q a n := by
    simp only [centeredPrimeCoeff, sub_div, ite_div, zero_div]
    congr 1
    ring
  simp_rw [he]
  rw [partialSum_centeredPrimeCoeff, primeClassSum_all]

private theorem exists_weighted_prime_correction (W : ℕ → ℝ) {q a : ℕ}
    (h : partialSum (centeredPrimeCoeff W q a) =O[atTop] (fun x : ℝ => x / Real.log x ^ 2)) :
    ∃ M : ℝ, (fun x => primeClassSum (fun n => W n / n) x q a -
        (∑ n ∈ Nat.primesLE ⌊x⌋₊, W n / n) / q.totient - M)
      =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) := by
  obtain ⟨M, hM⟩ := exists_partialSum_div_sub_isBigO_inv_log _ h
  exact ⟨M, by simpa only [partialSum_centeredPrimeCoeff_div] using hM⟩

/-- The first Mertens theorem in each fixed reduced residue class. -/
theorem mertens_first_progression {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x => primeClassSum (fun n => Real.log n / n) x q a - Real.log x / q.totient)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_weighted_prime_correction (fun n => Real.log n) (centeredPrimeCoeff_log_isBigO ha)
  have hlim := (hM.trans_tendsto Real.tendsto_log_atTop.inv_tendsto_atTop).add_const M
  simp only [sub_add_cancel, zero_add] at hlim
  apply ((hlim.isBigO_one ℝ).add (mertens_first_theorem.const_mul_left (q.totient : ℝ)⁻¹)).congr_left
  intro x
  ring

/-- The residue-class Mertens constant as the limit of the centered reciprocal prime sum. -/
def progressionMertensConstant (q a : ℕ) : ℝ :=
  limUnder atTop (fun x : ℝ => primeClassSum (fun n => (n : ℝ)⁻¹) x q a -
    Real.log (Real.log x) / q.totient)

/-- The reciprocal primes in a fixed reduced class have main term log log x/φ(q),
a class-dependent constant, and a remainder of order 1/log x. -/
theorem mertens_second_progression {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x => primeClassSum (fun n => (n : ℝ)⁻¹) x q a -
      (Real.log (Real.log x) / q.totient + progressionMertensConstant q a))
      =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) := by
  obtain ⟨M, hM⟩ := exists_weighted_prime_correction (fun _ => 1) (centeredPrimeCoeff_count_isBigO ha)
  simp only [one_div] at hM
  let A := M + meisselMertensConstant / q.totient
  have hA : (fun x => primeClassSum (fun n => (n : ℝ)⁻¹) x q a -
      (Real.log (Real.log x) / q.totient + A)) =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) := by
    apply (hM.add (mertens_second_theorem.const_mul_left (q.totient : ℝ)⁻¹)).congr_left
    intro x
    dsimp only [A]
    ring
  have hlim := (hA.trans_tendsto Real.tendsto_log_atTop.inv_tendsto_atTop).add_const A
  have hlim' : Tendsto (fun x : ℝ => primeClassSum (fun n => (n : ℝ)⁻¹) x q a -
      Real.log (Real.log x) / q.totient) atTop (𝓝 A) := by
    simpa only [sub_add_eq_sub_sub, sub_add_cancel, zero_add] using hlim
  rwa [show progressionMertensConstant q a = A from hlim'.limUnder_eq]

/-- Convergence of the reciprocal prime sum after subtracting its logarithmic growth. -/
theorem tendsto_primeClassSum_sub_log_log {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ => primeClassSum (fun n => (n : ℝ)⁻¹) x q a -
      Real.log (Real.log x) / q.totient) atTop (𝓝 (progressionMertensConstant q a)) := by
  have h := ((mertens_second_progression ha).trans_tendsto
    Real.tendsto_log_atTop.inv_tendsto_atTop).add_const (progressionMertensConstant q a)
  simpa only [sub_add_eq_sub_sub, sub_add_cancel, zero_add] using h

end AnalyticNumberTheory.PrimeDistribution
