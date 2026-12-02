import AnalyticNumberTheory.DirichletLFunctions.LeastQuadraticNonresidue
import AnalyticNumberTheory.DirichletLFunctions.QuadraticResidueCounts
import Mathlib.NumberTheory.SmoothNumbers

/-! # Prime divisors of quadratic nonresidues

Every nonsquare has a prime divisor that is a nonsquare. If the least
nonresidue is above Y, covering nonresidues by the multiples of these
large primes bounds their count by a prime harmonic sum.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- A natural number that is a nonsquare modulo p has a prime divisor that is also a nonsquare. -/
theorem exists_nonsquare_prime_dvd {n : ℕ} (hn : ¬ IsSquare (n : ZMod p)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ IsSquare (r : ZMod p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hprime : n.Prime
    · exact ⟨n, hprime, dvd_rfl, hn⟩
    have hn₂ : 2 ≤ n := by
      by_contra! h
      interval_cases n <;> simp at hn
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn₂).mp hprime
    by_cases hsa : IsSquare (a : ZMod p)
    · have hsb : ¬ IsSquare (b : ZMod p) := by
        intro hs
        exact hn (by rw [← hab, Nat.cast_mul]; exact hsa.mul hs)
      obtain ⟨r, hr, hrd, hrs⟩ := ih b hb hsb
      exact ⟨r, hr, by rw [← hab]; exact dvd_mul_of_dvd_right hrd a, hrs⟩
    · obtain ⟨r, hr, hrd, hrs⟩ := ih a ha hsa
      exact ⟨r, hr, by rw [← hab]; exact dvd_mul_of_dvd_left hrd b, hrs⟩

/-- If Y is below the least nonresidue, every nonresidue up to X has a prime divisor between Y and X. -/
theorem nonresidues_subset_roughNumbersUpTo (hp : p ≠ 2) {Y : ℕ}
    (hY : Y < leastQuadraticNonresidue p hp) (X : ℕ) :
    (Ioc 0 X).filter (fun n : ℕ => quadraticChar (ZMod p) (n : ZMod p) = -1) ⊆
      Nat.roughNumbersUpTo X (Y+1) := by
  intro n hn
  obtain ⟨hi, hs⟩ := mem_filter.mp hn
  obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp hi
  obtain ⟨r, hr, hd, hns⟩ := exists_nonsquare_prime_dvd (quadraticChar_neg_one_iff_not_isSquare.mp hs)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hn₀.ne', ?_⟩
  intro hsm
  have hrY := Nat.mem_smoothNumbers'.mp hsm r hr hd
  exact hns (isSquare_of_lt_leastQuadraticNonresidue hp (by omega))

/-- Counting the multiples of each possible prime divisor gives a sum of integer quotients. -/
theorem legendreCount_nonresidues_le_sum_div (hp : p ≠ 2) {Y : ℕ}
    (hY : Y < leastQuadraticNonresidue p hp) (X : ℕ) :
    legendreCount p X (-1) ≤ ∑ r ∈ Nat.primesLE X \ Nat.primesLE Y, X/r :=
  (card_le_card (nonresidues_subset_roughNumbersUpTo hp hY X)).trans (Nat.roughNumbersUpTo_card_le X (Y+1))

/-- The proportion of nonresidues is bounded by the sum of reciprocal primes in (Y,X]. -/
theorem legendreCount_nonresidues_le_prime_harmonic (hp : p ≠ 2) {Y : ℕ}
    (hY : Y < leastQuadraticNonresidue p hp) (X : ℕ) :
    (legendreCount p X (-1) : ℝ) ≤ (X : ℝ) * ∑ r ∈ Nat.primesLE X \ Nat.primesLE Y, (r : ℝ)⁻¹ := by
  calc
    _ ≤ ((∑ r ∈ Nat.primesLE X \ Nat.primesLE Y, X/r : ℕ) : ℝ) := by
      exact_mod_cast legendreCount_nonresidues_le_sum_div hp hY X
    _ = ∑ r ∈ Nat.primesLE X \ Nat.primesLE Y, ((X/r : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ r ∈ Nat.primesLE X \ Nat.primesLE Y, (X : ℝ)*(r : ℝ)⁻¹ := by
      apply sum_le_sum
      intro r hr
      have hr₀ := (Nat.mem_primesLE.mp (mem_sdiff.mp hr).1).2.pos
      rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hr₀)]
      exact_mod_cast Nat.div_mul_le_self X r
    _ = _ := (mul_sum ..).symm

end AnalyticNumberTheory.DirichletLFunctions
