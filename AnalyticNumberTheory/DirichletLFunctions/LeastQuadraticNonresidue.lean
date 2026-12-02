import AnalyticNumberTheory.DirichletLFunctions.OddCharacterSums
import AnalyticNumberTheory.DirichletLFunctions.RealPrimePowerCharacters

/-! # The least quadratic nonresidue at an odd prime

The initial interval below the least nonresidue contributes only ones
to the Legendre character sum. Its length is therefore bounded by the
odd-modulus Pólya–Vinogradov inequality.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

private theorem exists_nonsquare_rep (hp : p ≠ 2) :
    ∃ n : ℕ, n < p ∧ ¬ IsSquare (n : ZMod p) := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using hp)
  exact ⟨a.val, a.val_lt, by simpa using ha⟩

/-- The smallest natural representative of a quadratic nonresidue modulo an odd prime. -/
def leastQuadraticNonresidue (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : ℕ :=
  Nat.find (exists_nonsquare_rep hp)

/-- The least nonresidue belongs to the first period and is a nonsquare in the prime field. -/
theorem leastQuadraticNonresidue_spec (hp : p ≠ 2) :
    leastQuadraticNonresidue p hp < p ∧ ¬ IsSquare (leastQuadraticNonresidue p hp : ZMod p) :=
  Nat.find_spec (exists_nonsquare_rep hp)

/-- Every smaller natural representative is a square modulo p. -/
theorem isSquare_of_lt_leastQuadraticNonresidue (hp : p ≠ 2) {n : ℕ}
    (hn : n < leastQuadraticNonresidue p hp) : IsSquare (n : ZMod p) := by
  by_contra h
  exact Nat.find_min (exists_nonsquare_rep hp) hn ⟨hn.trans (leastQuadraticNonresidue_spec hp).1, h⟩

/-- The least nonresidue is at least two, because both zero and one are squares. -/
theorem two_le_leastQuadraticNonresidue (hp : p ≠ 2) : 2 ≤ leastQuadraticNonresidue p hp := by
  have hn := (leastQuadraticNonresidue_spec hp).2
  have h₀ : leastQuadraticNonresidue p hp ≠ 0 := by
    intro he
    exact hn (by simp [he])
  have h₁ : leastQuadraticNonresidue p hp ≠ 1 := by
    intro he
    exact hn (by simp [he])
  omega

/-- The least positive quadratic nonresidue is prime. -/
theorem leastQuadraticNonresidue_prime (hp : p ≠ 2) : (leastQuadraticNonresidue p hp).Prime := by
  by_contra hn
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (two_le_leastQuadraticNonresidue hp)).mp hn
  apply (leastQuadraticNonresidue_spec hp).2
  rw [← hab, Nat.cast_mul]
  exact (isSquare_of_lt_leastQuadraticNonresidue hp ha).mul (isSquare_of_lt_leastQuadraticNonresidue hp hb)

/-- At positive integers below the first nonresidue, the Legendre character equals one. -/
theorem legendreCharacter_eq_one_of_lt_leastQuadraticNonresidue (hp : p ≠ 2) {n : ℕ}
    (hn : 0 < n) (hn' : n < leastQuadraticNonresidue p hp) : legendreCharacter p n = 1 := by
  have h₀ := (ZMod.natCast_eq_zero_iff n p).not.mpr
    (Nat.not_dvd_of_pos_of_lt hn (hn'.trans (leastQuadraticNonresidue_spec hp).1))
  have h := (quadraticChar_one_iff_isSquare h₀).mpr (isSquare_of_lt_leastQuadraticNonresidue hp hn')
  change ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) = 1
  simp [h]

/-- The least quadratic nonresidue modulo an odd prime is strictly less than √p log p + 1. -/
theorem leastQuadraticNonresidue_lt_sqrt_mul_log_add_one (hp : p ≠ 2) :
    (leastQuadraticNonresidue p hp : ℝ) < Real.sqrt p * Real.log p + 1 := by
  let L := leastQuadraticNonresidue p hp
  have hL : 2 ≤ L := two_le_leastQuadraticNonresidue hp
  have hsum : (∑ n ∈ Ioc 0 (L-1), legendreCharacter p n) = ((L-1 : ℕ) : ℂ) := by
    calc
      _ = ∑ _n ∈ Ioc 0 (L-1), (1 : ℂ) := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨hn₀, hnL⟩ := mem_Ioc.mp hn
        exact legendreCharacter_eq_one_of_lt_leastQuadraticNonresidue hp hn₀ (show n < L by omega)
      _ = _ := by simp [Nat.card_Ioc]
  have hp' : p.Prime := Fact.out
  have h := polya_vinogradov_primitive_odd hp'.two_le (hp'.odd_of_ne_two hp)
    (legendreCharacter_real_primitive hp).2 0 (L-1)
  rw [zero_add, hsum, Complex.norm_natCast, Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_one] at h
  change (L : ℝ) < _
  linarith

end AnalyticNumberTheory.DirichletLFunctions
