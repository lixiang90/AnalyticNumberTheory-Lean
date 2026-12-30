import AnalyticNumberTheory.DirichletSeries.PrimePowerConvergence

/-! # A prime-only convergence criterion for geometric Euler factors -/

noncomputable section
open Complex Filter Nat
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

private theorem summable_geometric_tails {ι : Type*} {u : ι → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : Summable u) : Summable (fun n => u n / (1-u n)) := by
  apply Summable.of_norm_bounded_eventually (hs.mul_left 2)
  filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn
  have ht : 0 < 1-u n := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (hu n) ht.le),div_le_iff₀ ht]
  nlinarith [hu n]

variable {f : ℕ → ℂ} {s : ℂ}

/-- The absolute values of the terms restricted to the prime indices form
a summable family whenever the full series converges absolutely. -/
theorem summable_primeTerms (hs : LSeriesSummable f s) :
    Summable (fun p : Nat.Primes => ‖LSeries.term f s p‖) :=
  (show Summable _ from hs).norm.subtype Nat.Prime

/-- Complete multiplicativity passes to each term, including its complex power weight. -/
theorem IsCompletelyMultiplicative.term_pow (hf : IsCompletelyMultiplicative f)
    (s : ℂ) (n k : ℕ) : LSeries.term f s (n^k) = (LSeries.term f s n)^k :=
  map_pow (lseriesTermHom f hf.2.1 (fun m n _ _ => hf.2.2 m n) s) n k

/-- Absolute convergence requires strict convergence of every local geometric series. -/
theorem IsCompletelyMultiplicative.norm_term_prime_lt_one (hf : IsCompletelyMultiplicative f)
    (h : LSeriesSummable f s) {p : ℕ} (hp : p.Prime) : ‖LSeries.term f s p‖ < 1 := by
  rw [LSeries.term_of_ne_zero hp.ne_zero,div_eq_mul_inv,← cpow_neg]
  exact norm_prime_term_lt_one_of_monoidWithZeroHom hf.toMonoidWithZeroHom h hp

/-- For a convergent geometric factor the nonconstant mass is exactly
the local ratio divided by one minus that ratio. -/
theorem IsCompletelyMultiplicative.primePowerMass_eq (hf : IsCompletelyMultiplicative f)
    {p : ℕ} (h : ‖LSeries.term f s p‖ < 1) :
    primePowerMass f s p = ‖LSeries.term f s p‖ / (1 - ‖LSeries.term f s p‖) := by
  calc
    _ = ∑' k : ℕ, ‖LSeries.term f s p‖ * ‖LSeries.term f s p‖^k := by
      apply tsum_congr
      intro k
      rw [hf.term_pow,norm_pow]
      exact _root_.pow_succ' _ _
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg _) h,div_eq_mul_inv]

/-- For completely multiplicative coefficients one need only check a sum over
primes and the strict inequality on every individual geometric ratio. -/
theorem IsCompletelyMultiplicative.summable_iff_primeTerms_and_local
    (hf : IsCompletelyMultiplicative f) :
    LSeriesSummable f s ↔ Summable (fun p : Nat.Primes => ‖LSeries.term f s p‖) ∧
      ∀ p : ℕ, p.Prime → ‖LSeries.term f s p‖ < 1 := by
  refine ⟨fun hs => ⟨summable_primeTerms hs,fun _ => hf.norm_term_prime_lt_one hs⟩,?_⟩
  rintro ⟨hs,hp⟩
  apply (summable_iff_localTerms_and_primePowerMass hf.isMultiplicative).mpr
  constructor
  · intro p
    change Summable (fun k : ℕ => ‖LSeries.term f s ((p:ℕ)^k)‖)
    simp only [hf.term_pow,norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) (hp p p.prop)
  · apply (summable_geometric_tails (fun _ => norm_nonneg _) hs).congr
    exact fun p => (hf.primePowerMass_eq (hp p p.prop)).symm

end AnalyticNumberTheory.DirichletSeries
