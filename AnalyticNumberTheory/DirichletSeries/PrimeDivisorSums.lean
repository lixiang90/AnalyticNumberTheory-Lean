import AnalyticNumberTheory.DirichletSeries.PowerDilation
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # Prime-supported coefficients and the number of distinct prime factors -/

noncomputable section
open Complex
open scoped ArithmeticFunction.omega

namespace AnalyticNumberTheory.DirichletSeries

variable {s : ℂ} {f : ℕ → ℂ}

/-- Coefficients of norm at least one on the primes force the real part
of any point of absolute convergence to exceed one. -/
theorem one_lt_re_of_summable_of_one_le_norm_prime (hf : LSeriesSummable f s)
    (hp : ∀ p : ℕ, p.Prime → 1 ≤ ‖f p‖) : 1 < s.re := by
  rw [LSeriesSummable] at hf
  have h : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-s.re)) := by
    refine (hf.norm.subtype Nat.Prime).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    change (p.val : ℝ) ^ (-s.re) ≤ ‖LSeries.term f s p.val‖
    rw [LSeries.norm_term_eq,ite_eq_right p.prop.ne_zero,Real.rpow_neg p.val.cast_nonneg,
      ← one_div]
    exact div_le_div_of_nonneg_right (hp _ p.prop) (by positivity)
  exact neg_lt_neg_iff.mp (Nat.Primes.summable_rpow.mp h)

/-- Restrict a weight to the primes by setting all other coefficients to zero. -/
def primeRestriction (f : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then f n else 0

/-- The absolute convergence criterion for a weighted sum over primes. -/
theorem summable_primeRestriction_iff :
    LSeriesSummable (primeRestriction f) s ↔
      Summable (fun p : Nat.Primes => f p / (p : ℂ)^s) := by
  have hinj : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  rw [LSeriesSummable,← hinj.summable_iff]
  · apply summable_congr
    intro p
    rw [Function.comp_apply,LSeries.term_of_ne_zero p.prop.ne_zero,primeRestriction,ite_eq_left p.prop]
  · intro n hn
    have hp : ¬ n.Prime := fun hp => hn ⟨⟨n,hp⟩,rfl⟩
    simp [LSeries.term,primeRestriction,hp]

/-- The prime-supported L-series is the sum indexed by the type of primes. -/
theorem LSeries_primeRestriction (f : ℕ → ℂ) (s : ℂ) :
    LSeries (primeRestriction f) s = ∑' p : Nat.Primes, f p / (p : ℂ)^s := by
  have hinj : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  rw [LSeries,← hinj.tsum_eq]
  · apply tsum_congr
    intro p
    rw [LSeries.term_of_ne_zero p.prop.ne_zero,primeRestriction,ite_eq_left p.prop]
  · intro n hn
    by_contra h
    have hp : ¬ n.Prime := fun hp => h ⟨⟨n,hp⟩,rfl⟩
    exact hn (by simp [LSeries.term,primeRestriction,hp])

/-- Weighted sums over distinct prime divisors correspond to multiplying
the weighted prime series by the Riemann zeta function. -/
theorem LSeries_sum_primeFactors (hs : 1 < s.re)
    (hf : Summable (fun p : Nat.Primes => f p / (p : ℂ)^s)) :
    LSeriesSummable (fun n => ∑ p ∈ n.primeFactors, f p) s ∧
      LSeries (fun n => ∑ p ∈ n.primeFactors, f p) s =
        riemannZeta s * ∑' p : Nat.Primes, f p / (p : ℂ)^s := by
  have he (n : ℕ) : ∑ p ∈ n.divisors, primeRestriction f p = ∑ p ∈ n.primeFactors, f p := by
    rw [Nat.primeFactors_eq_to_filter_divisors_prime,Finset.sum_filter]
    rfl
  simpa only [he,LSeries_primeRestriction] using
    LSeries_divisorSum hs (summable_primeRestriction_iff.mpr hf)

/-- The prime zeta series converges absolutely exactly in Re(s) > 1. -/
theorem summable_prime_cpow_iff :
    Summable (fun p : Nat.Primes => 1 / (p : ℂ)^s) ↔ 1 < s.re := by
  change Summable (fun p : Nat.Primes => (1 : ℕ → ℂ) p / (p : ℂ)^s) ↔ _
  rw [← summable_primeRestriction_iff]
  constructor
  · exact fun h => one_lt_re_of_summable_of_one_le_norm_prime h
      fun p hp => by simp [primeRestriction,hp]
  · intro hs
    have h := LSeriesSummable_one_iff.mpr hs
    rw [LSeriesSummable,← summable_norm_iff] at h ⊢
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => LSeries.norm_term_le s ?_
    by_cases hp : n.Prime <;> simp [primeRestriction,hp]

/-- The Dirichlet series of the number of distinct prime factors is ζ(s)
times the prime zeta series. -/
theorem LSeries_omega (hs : 1 < s.re) :
    LSeriesSummable (fun n => (ω n : ℂ)) s ∧
      LSeries (fun n => (ω n : ℂ)) s =
        riemannZeta s * ∑' p : Nat.Primes, 1 / (p : ℂ)^s := by
  simpa [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] using
    LSeries_sum_primeFactors (f := 1) hs (summable_prime_cpow_iff.mpr hs)

/-- The series of the number of distinct prime factors diverges absolutely
on the entire boundary line and to its left. -/
theorem LSeriesSummable_omega_iff :
    LSeriesSummable (fun n => (ω n : ℂ)) s ↔ 1 < s.re :=
  ⟨fun h => one_lt_re_of_summable_of_one_le_norm_prime h fun p hp => by
    simp [ArithmeticFunction.cardDistinctFactors_apply_prime hp],fun hs => (LSeries_omega hs).1⟩

end AnalyticNumberTheory.DirichletSeries
