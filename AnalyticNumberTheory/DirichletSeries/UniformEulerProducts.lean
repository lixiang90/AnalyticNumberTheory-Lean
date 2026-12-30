import AnalyticNumberTheory.DirichletSeries.PrimePowerConvergence
import AnalyticNumberTheory.AnalyticTools.Gamma.InfiniteProducts
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! # Uniform convergence and the zeros of general Euler products -/

noncomputable section
open Complex Filter Set Nat
open scoped LSeries.notation
open AnalyticNumberTheory.AnalyticTools.Gamma
namespace AnalyticNumberTheory.DirichletSeries

/-- The local series at p, with its constant term included. -/
def localEulerSeries (f : ℕ → ℂ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  ∑' k : ℕ, LSeries.term f s ((p:ℕ)^k)

variable {f : ℕ → ℂ} {s₀ s : ℂ}

/-- Uniform convergence of each local series on the closed half-plane
through a point of absolute convergence of the global series. -/
theorem hasSumUniformlyOn_localEulerSeries (hs : LSeriesSummable f s₀) (p : Nat.Primes) :
    HasSumUniformlyOn (fun k : ℕ => fun s : ℂ => LSeries.term f s ((p:ℕ)^k))
      (localEulerSeries f p) {s : ℂ | s₀.re ≤ s.re} :=
  HasSumUniformlyOn.of_norm_le_summable (summable_localTerms hs p.prop)
    (fun _ _ ht => LSeries.norm_term_le_of_re_le_re f ht _)

/-- A single majorant for the difference of the local factor from one,
independent of the imaginary part. -/
theorem norm_localEulerSeries_sub_one_le (h₁ : f 1 = 1) (hs : LSeriesSummable f s₀)
    (p : Nat.Primes) (ht : s₀.re ≤ s.re) :
    ‖localEulerSeries f p s - 1‖ ≤ primePowerMass f s₀ p := by
  have ha := hs.of_re_le_re ht
  have ht₀ := (summable_primePowerTerms hs).prod_factor p
  have ht₁ := (summable_primePowerTerms ha).prod_factor p
  have he := (summable_localTerms ha p.prop).of_norm.tsum_eq_zero_add
  rw [localEulerSeries,he,pow_zero,show LSeries.term f s 1 = 1 by simp [h₁],add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm ht₁).trans
    (ht₁.tsum_le_tsum (fun _ => LSeries.norm_term_le_of_re_le_re f ht _) ht₀)

/-- The sum of the deviations in norm is finite at every absolute
convergence point, with no nonvanishing assumption on the local factors. -/
theorem summable_norm_localEulerSeries_sub_one (h₁ : f 1 = 1) (hs : LSeriesSummable f s) :
    Summable (fun p : Nat.Primes => ‖localEulerSeries f p s - 1‖) :=
  (summable_primePowerMass hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_localEulerSeries_sub_one_le h₁ hs p le_rfl)

/-- Uniform convergence of the absolute deviation series on the whole closed
right half-plane, including a boundary line when it converges absolutely. -/
theorem hasSumUniformlyOn_norm_localEulerSeries (h₁ : f 1 = 1) (hs : LSeriesSummable f s₀) :
    HasSumUniformlyOn (fun p : Nat.Primes => fun s : ℂ => ‖localEulerSeries f p s - 1‖)
      (fun s => ∑' p : Nat.Primes, ‖localEulerSeries f p s - 1‖) {s : ℂ | s₀.re ≤ s.re} := by
  apply HasSumUniformlyOn.of_norm_le_summable (summable_primePowerMass hs)
  intro p s ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_localEulerSeries_sub_one_le h₁ hs p ht

/-- The Euler product converges uniformly to the L-series on the closed half-plane
through an absolute convergence point. The finite subsets of primes are unrestricted. -/
theorem hasProdUniformlyOn_localEulerSeries (h₁ : f 1 = 1)
    (hm : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n) (hs : LSeriesSummable f s₀) :
    HasProdUniformlyOn (localEulerSeries f) (LSeries f) {s : ℂ | s₀.re ≤ s.re} := by
  have hu := hasProdUniformlyOn_one_add_of_le (a := fun p s => localEulerSeries f p s - 1)
    (S := {s : ℂ | s₀.re ≤ s.re}) (summable_primePowerMass hs)
    (fun p _ ht => norm_localEulerSeries_sub_one_le h₁ hs p ht)
  simp only [add_sub_cancel] at hu
  exact hu.congr_right (fun _ ht => eulerProduct_tprod_of_coprime_mul h₁ hm (hs.of_re_le_re ht))

/-- Within absolute convergence a multiplicative series vanishes if and only
if a single local Euler series vanishes. -/
theorem LSeries_eq_zero_iff_localEulerSeries (h₁ : f 1 = 1)
    (hm : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n) (hs : LSeriesSummable f s) :
    LSeries f s = 0 ↔ ∃ p : Nat.Primes, localEulerSeries f p s = 0 := by
  rw [← eulerProduct_tprod_of_coprime_mul h₁ hm hs]
  exact tprod_eq_zero_iff_exists_eq_zero (summable_norm_localEulerSeries_sub_one h₁ hs)

/-- Nonvanishing criterion in terms of the individual Euler factors. -/
theorem LSeries_ne_zero_iff_localEulerSeries {a : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) (hs : LSeriesSummable ↗a s) :
    LSeries ↗a s ≠ 0 ↔ ∀ p : Nat.Primes, localEulerSeries ↗a p s ≠ 0 := by
  simpa only [ne_eq,not_exists] using not_congr (LSeries_eq_zero_iff_localEulerSeries ha.1 ha.2 hs)

end AnalyticNumberTheory.DirichletSeries
