import AnalyticNumberTheory.DirichletLFunctions.OddCharacterSums
import AnalyticNumberTheory.DirichletLFunctions.RealPrimePowerCharacters

/-! # Counts of quadratic residues and nonresidues

On an initial interval the two nonzero Legendre signs partition the
integers coprime to the modulus. Their difference is the Legendre sum,
so Pólya–Vinogradov gives a discrepancy bound at every cutoff.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {p : ℕ} [Fact p.Prime]

/-- Number of integers in (0,X] at which the quadratic character modulo p has the given sign. -/
def legendreCount (p : ℕ) [Fact p.Prime] (X : ℕ) (ε : ℤ) : ℕ :=
  ((Ioc 0 X).filter (fun n : ℕ => quadraticChar (ZMod p) (n : ZMod p) = ε)).card

/-- Adding the two nonzero signs and the multiples of p counts the whole initial interval. -/
theorem legendreCount_add_nonresidues_add_multiples (X : ℕ) :
    legendreCount p X 1 + legendreCount p X (-1) + X/p = X := by
  calc
    _ = ∑ n ∈ Ioc 0 X, ((if quadraticChar (ZMod p) (n : ZMod p) = 1 then 1 else 0) +
          (if quadraticChar (ZMod p) (n : ZMod p) = -1 then 1 else 0) +
          (if p ∣ n then 1 else 0) : ℕ) := by
      simp [sum_add_distrib, legendreCount, Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ _n ∈ Ioc 0 X, (1 : ℕ) := by
      apply sum_congr rfl
      intro n _
      by_cases hd : p ∣ n
      · simp [hd, (ZMod.natCast_eq_zero_iff n p).mpr hd]
      · have hn := (ZMod.natCast_eq_zero_iff n p).not.mpr hd
        rcases quadraticChar_dichotomy hn with h | h <;> simp [h, hd]
    _ = X := by simp [Nat.card_Ioc]

/-- The Legendre character sum is the difference of the two class counts. -/
theorem sum_legendreCharacter_eq_count_sub (X : ℕ) :
    (∑ n ∈ Ioc 0 X, legendreCharacter p n) =
      (legendreCount p X 1 : ℂ) - (legendreCount p X (-1) : ℂ) := by
  rw [legendreCount, legendreCount, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  change ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) = _
  by_cases hn : (n : ZMod p) = 0
  · simp [hn]
  · rcases quadraticChar_dichotomy hn with h | h <;> simp [h]

/-- At an odd prime the difference of the residue and nonresidue counts is below √p log p in modulus. -/
theorem abs_legendreCount_sub_lt (hp : p ≠ 2) (X : ℕ) :
    |(legendreCount p X 1 : ℝ) - (legendreCount p X (-1) : ℝ)| < Real.sqrt p * Real.log p := by
  have hp' : p.Prime := Fact.out
  have h := polya_vinogradov_primitive_odd hp'.two_le (hp'.odd_of_ne_two hp)
    (legendreCharacter_real_primitive hp).2 0 X
  rw [zero_add, sum_legendreCharacter_eq_count_sub] at h
  have he : ((legendreCount p X 1 : ℂ) - (legendreCount p X (-1) : ℂ)) =
      (((legendreCount p X 1 : ℝ) - (legendreCount p X (-1) : ℝ) : ℝ) : ℂ) := by simp
  simpa only [he, Complex.norm_real, Real.norm_eq_abs] using h

/-- Each nonzero sign count differs from half the number of nonmultiples by less than √p log p / 2. -/
theorem legendreCount_discrepancy (hp : p ≠ 2) (X : ℕ) :
    |(legendreCount p X 1 : ℝ) - ((X : ℝ) - ((X/p : ℕ) : ℝ))/2| < Real.sqrt p * Real.log p / 2 ∧
    |(legendreCount p X (-1) : ℝ) - ((X : ℝ) - ((X/p : ℕ) : ℝ))/2| < Real.sqrt p * Real.log p / 2 := by
  have ht : (legendreCount p X 1 : ℝ) + (legendreCount p X (-1) : ℝ) + ((X/p : ℕ) : ℝ) = X := by
    exact_mod_cast legendreCount_add_nonresidues_add_multiples (p := p) X
  obtain ⟨hl, hu⟩ := abs_lt.mp (abs_legendreCount_sub_lt hp X)
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

/-- Within the first period the center of both counts is X/2. -/
theorem legendreCount_discrepancy_of_lt (hp : p ≠ 2) {X : ℕ} (hX : X < p) :
    |(legendreCount p X 1 : ℝ) - (X : ℝ)/2| < Real.sqrt p * Real.log p / 2 ∧
    |(legendreCount p X (-1) : ℝ) - (X : ℝ)/2| < Real.sqrt p * Real.log p / 2 := by
  simpa [Nat.div_eq_of_lt hX] using legendreCount_discrepancy hp X

end AnalyticNumberTheory.DirichletLFunctions
