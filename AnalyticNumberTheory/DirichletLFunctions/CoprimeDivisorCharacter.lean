import AnalyticNumberTheory.DirichletLFunctions.Characters
import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola

/-! # Character divisor sums restricted to reduced residues

Restricting a divisor sum to integers coprime to the modulus yields the
Dirichlet convolution of the given character with the principal character.
The summatory function therefore admits the square-root hyperbola split.
-/

noncomputable section

open Finset AnalyticNumberTheory.DivisorProblems
open scoped LSeries.notation

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ}

/-- Sum the character over the divisors of each positive integer up to x coprime to its modulus. -/
def coprimeCharacterDivisorSum (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime q), ∑ d ∈ n.divisors, χ d

/-- Convolution with the principal character restricts the divisor sum to the reduced residue classes. -/
theorem character_convolution_principal (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ((fun d : ℕ => χ d) ⍟ (fun m : ℕ => (1 : DirichletCharacter ℂ q) m)) n =
      (1 : DirichletCharacter ℂ q) n * ∑ d ∈ n.divisors, χ d := by
  rw [LSeries.convolution_def, ← Nat.sum_divisorsAntidiagonal (fun d _ => χ (d : ℕ)), mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have he : (p.1 : ZMod q)*(p.2 : ZMod q) = (n : ZMod q) := by
    rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  have hid : (1 : DirichletCharacter ℂ q) p.1 * χ p.1 = χ p.1 := by
    rw [← MulChar.mul_apply, one_mul]
  rw [← he, map_mul]
  calc
    _ = ((1 : DirichletCharacter ℂ q) p.1 * χ p.1) * (1 : DirichletCharacter ℂ q) p.2 := by rw [hid]
    _ = _ := by ring

/-- The coprimality-restricted sum is the partial sum of a convolution of two multiplicative characters. -/
theorem coprimeCharacterDivisorSum_eq_convolution (χ : DirichletCharacter ℂ q) (x : ℝ) :
    coprimeCharacterDivisorSum χ x =
      partialSum ((fun d : ℕ => χ d) ⍟ (fun m : ℕ => (1 : DirichletCharacter ℂ q) m)) x := by
  rw [coprimeCharacterDivisorSum, partialSum, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [character_convolution_principal]
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn), one_mul]
  · rw [ite_eq_right hn, (1 : DirichletCharacter ℂ q).map_nonunit (fun hu => hn ((ZMod.isUnit_iff_coprime n q).mp hu)), zero_mul]

/-- Exact hyperbola decomposition with the character tail grouped in the second sum. -/
theorem coprimeCharacterDivisorSum_hyperbola (χ : DirichletCharacter ℂ q) (x : ℝ) :
    coprimeCharacterDivisorSum χ x =
      (∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊, χ d * partialSum (fun m : ℕ => (1 : DirichletCharacter ℂ q) m) (x/d)) +
      ∑ m ∈ Icc 1 ⌊Real.sqrt x⌋₊, (1 : DirichletCharacter ℂ q) m *
        (partialSum (fun d : ℕ => χ d) (x/m) - partialSum (fun d : ℕ => χ d) (Real.sqrt x)) := by
  rw [coprimeCharacterDivisorSum_eq_convolution, dirichlet_hyperbola_sqrt]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, partialSum]
  ring

end AnalyticNumberTheory.DirichletLFunctions
