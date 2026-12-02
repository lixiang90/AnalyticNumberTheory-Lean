import AnalyticNumberTheory.AnalyticTools.CyclicPrefixSineSeries
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepFourier

/-! # Harmonics of the translated character sum

Pairing the positive and negative exponentials in one real sine
harmonic gives two twisted Gauss sums. Summing up to a finite cutoff
recovers exactly the sine approximation of the character staircase.
-/

noncomputable section

open Complex Finset AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.ExponentialSums
open AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- A character-weighted sum of translated exponentials separates into a Gauss sum and the phase in y. -/
theorem sum_character_translated_phase (χ : DirichletCharacter ℂ q) (k : ℤ) (y : ℝ) :
    (∑ a : ZMod q, χ a * e ((k : ℝ)*(y-(a.val : ℝ)/q))) =
      gaussSum χ (-(k : ZMod q)) * e ((k : ℝ)*y) := by
  rw [sum_residues_eq_range, ← Int.cast_neg, gaussSum_int_eq_sum_range, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [ZMod.val_natCast_of_lt (mem_range.mp hj),
    show (k : ℝ)*(y-(j : ℝ)/q) = (-(k : ℝ)*(j : ℝ)/q) + (k : ℝ)*y by ring, e_add]
  have hp : e (-(k : ℝ)*(j : ℝ)/q) = exp (2*(Real.pi : ℂ)*I*((-k : ℤ) : ℂ)*(j : ℂ)/q) := by
    unfold e
    push_cast
    congr 1
    ring
  rw [hp]
  exact (mul_assoc ..).symm

/-- The normalized real sine is the difference of its opposite additive phases divided by twice its imaginary weight. -/
theorem sine_harmonic_eq_phases (n : ℕ) (z : ℝ) :
    ((Real.sin (2*Real.pi*n*z)/(Real.pi*n) : ℝ) : ℂ) =
      (e ((n : ℝ)*z) - e (-(n : ℝ)*z))/(2*(Real.pi : ℂ)*I*n) := by
  simp only [e, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_neg]
  rw [show -(2*(Real.pi : ℂ)*(n : ℂ)*(z : ℂ))*I = 2*(Real.pi : ℂ)*(-(n : ℂ)*(z : ℂ))*I by ring,
    show 2*(Real.pi : ℂ)*(n : ℂ)*(z : ℂ)*I = 2*(Real.pi : ℂ)*((n : ℂ)*(z : ℂ))*I by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring

/-- The normalized real cosine is the sum of the two opposite additive phases divided by twice its weight. -/
theorem cosine_harmonic_eq_phases (n : ℕ) (z : ℝ) :
    ((Real.cos (2*Real.pi*n*z)/(Real.pi*n) : ℝ) : ℂ) =
      (e ((n : ℝ)*z) + e (-(n : ℝ)*z))/(2*(Real.pi : ℂ)*n) := by
  simp only [e, Complex.ofReal_div, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_neg]
  rw [show -(2*(Real.pi : ℂ)*(n : ℂ)*(z : ℂ))*I = 2*(Real.pi : ℂ)*(-(n : ℂ)*(z : ℂ))*I by ring,
    show 2*(Real.pi : ℂ)*(n : ℂ)*(z : ℂ)*I = 2*(Real.pi : ℂ)*((n : ℂ)*(z : ℂ))*I by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- One translated harmonic sine, summed with character weights, equals its paired Gauss harmonics. -/
theorem sum_character_sine_harmonic (χ : DirichletCharacter ℂ q) (n : ℕ) (y : ℝ) :
    (∑ a : ZMod q, χ a * ((Real.sin (2*Real.pi*n*(y-(a.val : ℝ)/q))/(Real.pi*n) : ℝ) : ℂ)) =
      (gaussSum χ (-(n : ZMod q)) * e ((n : ℝ)*y) -
        gaussSum χ (n : ZMod q) * e (-(n : ℝ)*y))/(2*(Real.pi : ℂ)*I*n) := by
  have hp := sum_character_translated_phase χ (n : ℤ) y
  have hm := sum_character_translated_phase χ (-(n : ℤ)) y
  simp only [Int.cast_natCast, Int.cast_neg, neg_neg] at hp hm
  rw [← hp, ← hm, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sine_harmonic_eq_phases, mul_div_assoc', mul_sub]

/-- The symmetric finite Fourier sum, including the constant term and the paired nonzero frequencies. -/
def characterFourierPartialSum (χ : DirichletCharacter ℂ q) (H : ℕ) (y : ℝ) : ℂ :=
  characterPrefixMean χ + ∑ n ∈ Ioc 0 H,
    (gaussSum χ (-(n : ZMod q)) * e ((n : ℝ)*y) -
      gaussSum χ (n : ZMod q) * e (-(n : ℝ)*y))/(2*(Real.pi : ℂ)*I*n)

/-- The finite Gauss expansion is exactly the sine-polynomial approximation of the inclusive staircase. -/
theorem characterFourierPartialSum_eq_sineApprox {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (H : ℕ) (y : ℝ) :
    characterFourierPartialSum χ H y = cyclicPrefixSineApprox (fun a => χ a) H y := by
  rw [characterFourierPartialSum, cyclicPrefixSineApprox, characterPrefixMean_eq_neg_first_moment hne,
    characterResidueMoment]
  congr 1
  simp only [sawtoothSineSum, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => (sum_character_sine_harmonic χ n y).symm

end AnalyticNumberTheory.DirichletLFunctions
