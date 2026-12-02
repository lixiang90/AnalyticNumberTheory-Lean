import AnalyticNumberTheory.DirichletLFunctions.LegendreFirstMoment

/-! # Quadratic residue excess below half a prime

The Legendre first moment and the character sum over the lower half-period
are related by multiplication by two. At primes congruent to three modulo
four, positivity at one implies that quadratic residues outnumber nonresidues
in that half-interval.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- Signed count of quadratic residues and nonresidues among representatives below p/2. -/
def quadraticResidueExcess (p : ℕ) [Fact p.Prime] : ℤ :=
  characterLowerHalfSum (quadraticChar (ZMod p))

/-- The excess equals the Legendre symbol summed from 1 through ⌊p/2⌋. -/
theorem quadraticResidueExcess_eq_sum (hp : p ≠ 2) :
    quadraticResidueExcess p = ∑ n ∈ Icc 1 (p / 2), legendreSym p n := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have h0 : 0 ∈ range ((p + 1) / 2) := by rw [mem_range]; omega
  have he : Icc 1 (p / 2) = (range ((p + 1) / 2)).erase 0 := by
    ext n
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  rw [quadraticResidueExcess, characterLowerHalfSum_eq_range, he, sum_erase_eq_sub h0]
  simp [legendreSym]

private theorem two_ne_zero_mod_prime (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff 2 p).not.mpr fun h =>
    hp (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out : p.Prime).ne_one)

/-- Doubling gives the signed half count in terms of the full integer first moment. -/
theorem quadraticResidueExcess_mul_prime (hp : p ≠ 2) :
    (p : ℤ) * quadraticResidueExcess p = (legendreSym p 2 - 2) * legendreFirstMoment p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have h2 := two_ne_zero_mod_prime hp
  simpa only [quadraticResidueExcess, legendreFirstMoment, legendreSym, Int.cast_ofNat] using
    characterLowerHalfSum_mul_modulus (quadraticChar (ZMod p)) h2.isUnit
      (quadraticChar_sum_zero hchar) (quadraticChar_sq_one h2)

private theorem legendre_two_lt_two (hp : p ≠ 2) : legendreSym p 2 < 2 := by
  have hz : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa only [Int.cast_ofNat] using two_ne_zero_mod_prime hp
  rcases legendreSym.eq_one_or_neg_one p hz with h | h <;> omega

/-- For primes 3 modulo 4 the signed count in the lower half is positive. -/
theorem quadraticResidueExcess_pos (hp : p % 4 = 3) : 0 < quadraticResidueExcess p := by
  have h2 : p ≠ 2 := by omega
  have hprod := mul_pos_of_neg_of_neg (sub_neg.mpr (legendre_two_lt_two h2)) (legendreFirstMoment_neg hp)
  rw [← quadraticResidueExcess_mul_prime h2] at hprod
  exact (mul_pos_iff_of_pos_left (Int.natCast_pos.mpr (Fact.out : p.Prime).pos)).mp hprod

/-- The integer excess equals the difference of the actual finite cardinalities. -/
theorem quadraticResidueExcess_eq_card_sub (hp : p ≠ 2) :
    quadraticResidueExcess p =
      (((Icc 1 (p / 2)).filter (fun n : ℕ => IsSquare (n : ZMod p))).card : ℤ) -
      (((Icc 1 (p / 2)).filter (fun n : ℕ => ¬ IsSquare (n : ZMod p))).card : ℤ) := by
  rw [quadraticResidueExcess_eq_sum hp, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
  have hnlt : n < p := by have := (Fact.out : p.Prime).pos; omega
  have hn0 : (n : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff n p).not.mpr
    (Nat.not_dvd_of_pos_of_lt hn1 hnlt)
  by_cases hs : IsSquare (n : ZMod p)
  · simp [hs, (legendreSym.eq_one_iff' p hn0).mpr hs]
  · simp [hs, (legendreSym.eq_neg_one_iff' p).mpr hs]

/-- Below p/2 there are strictly more quadratic residues than nonresidues if p is 3 modulo 4. -/
theorem card_nonresidues_lt_card_residues_lower_half (hp : p % 4 = 3) :
    ((Icc 1 (p / 2)).filter (fun n : ℕ => ¬ IsSquare (n : ZMod p))).card <
      ((Icc 1 (p / 2)).filter (fun n : ℕ => IsSquare (n : ZMod p))).card := by
  have h := quadraticResidueExcess_pos hp
  rw [quadraticResidueExcess_eq_card_sub (by omega : p ≠ 2)] at h
  exact_mod_cast sub_pos.mp h

/-- The positive lower-half character sum gives a second exact formula for L(1,χₚ). -/
theorem legendre_LFunction_one_eq_excess (hp : p % 4 = 3) :
    (legendreCharacter p).LFunction 1 =
      ((Real.pi * quadraticResidueExcess p /
        (Real.sqrt p * (2 - (legendreSym p 2 : ℝ))) : ℝ) : ℂ) := by
  have h2 : p ≠ 2 := by omega
  rw [legendre_LFunction_one_of_three_mod_four hp, ← legendreFirstMoment_cast_real]
  apply congrArg Complex.ofReal
  have h := congrArg (fun n : ℤ => (n : ℝ)) (quadraticResidueExcess_mul_prime h2)
  push_cast at h
  have hc : (2 : ℝ) - legendreSym p 2 ≠ 0 := (sub_pos.mpr (by exact_mod_cast legendre_two_lt_two h2)).ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hr : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)).ne'
  field_simp [hc, hp0, hr]
  linear_combination -h

end AnalyticNumberTheory.DirichletLFunctions
