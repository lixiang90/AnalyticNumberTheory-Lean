import AnalyticNumberTheory.DirichletLFunctions.PeriodicFourierEnergy
import AnalyticNumberTheory.DirichletLFunctions.GaussSums

/-! # Primitivity criteria from the Gauss transform

Parseval detects the total squared mass. The universal bound at frequency one
is attained precisely at primitive level, which makes the all-frequency twist
identity and the vanishing of every nonunit frequency equivalent to primitivity.
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The universal √q bound at frequency one is attained precisely by primitive
characters. This includes the unique character of modulus one. -/
theorem norm_gaussSum_one_eq_sqrt_iff (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ 1‖ = Real.sqrt q ↔ χ.IsPrimitive := by
  constructor
  · intro H
    rw [norm_gaussSum_one_eq] at H
    split_ifs at H
    · apply (DirichletCharacter.isPrimitive_def _).mpr
      have hc : (χ.conductor:ℝ) = (q:ℝ) := (Real.sqrt_inj (by positivity) (by positivity)).mp H
      exact_mod_cast hc
    · exact ((Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos q)).ne' H.symm).elim
  · exact norm_gaussSum_one_of_isPrimitive

private theorem sum_norm_char_sq (χ : DirichletCharacter ℂ q) :
    ∑ t : ZMod q, ‖χ t‖^2 = (q.totient:ℝ) :=
  (div_left_inj₀ (by exact_mod_cast NeZero.ne q : (q:ℝ) ≠ 0)).mp (periodicNormMean_char χ)

/-- Parseval for Gauss sums. The energy over every frequency, including zero,
is q times the number of invertible residue classes, for any character. -/
theorem sum_sq_norm_gaussSum (χ : DirichletCharacter ℂ q) :
    ∑ a : ZMod q, ‖gaussSum χ a‖^2 = (q:ℝ)*q.totient := by
  calc
    _ = ∑ a : ZMod q, ‖gaussSum χ (-a)‖^2 :=
      (Equiv.sum_comp (Equiv.neg (ZMod q)) (fun a => ‖gaussSum χ a‖^2)).symm
    _ = _ := by simpa only [dft_eq_gaussSum, sum_norm_char_sq] using periodic_dft_parseval χ

/-- The identity G(χ,a) = conjugate(χ(a)) G(χ,1) at every residue characterizes
primitivity, including the character of modulus one. -/
theorem gaussSum_twist_iff_isPrimitive (χ : DirichletCharacter ℂ q) :
    (∀ a : ZMod q, gaussSum χ a = star (χ a)*gaussSum χ 1) ↔ χ.IsPrimitive := by
  constructor
  · intro H
    have ht : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have henergy := sum_sq_norm_gaussSum χ
    have htotal : (∑ a : ZMod q, ‖gaussSum χ a‖^2) = (q.totient:ℝ)*‖gaussSum χ 1‖^2 := by
      trans ∑ a : ZMod q, ‖χ a‖^2*‖gaussSum χ 1‖^2
      · exact sum_congr rfl fun a _ => by rw [H a,norm_mul,norm_star,mul_pow]
      · rw [← sum_mul, sum_norm_char_sq]
    have hs : ‖gaussSum χ 1‖^2 = q := by
      apply mul_left_cancel₀ ht
      linarith only [htotal,henergy]
    apply (norm_gaussSum_one_eq_sqrt_iff χ).mp
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hs)
  · exact fun h a => gaussSum_eq_star_mul_of_isPrimitive h a

/-- Vanishing at every nonunit frequency characterizes primitivity: at units
the conjugate-twist identity already holds for every character. -/
theorem isPrimitive_iff_gaussSum_vanishes_on_nonunits (χ : DirichletCharacter ℂ q) :
    χ.IsPrimitive ↔ ∀ a : ZMod q, ¬IsUnit a → gaussSum χ a = 0 := by
  rw [← gaussSum_twist_iff_isPrimitive]
  constructor
  · intro H a ha
    simp [H a, MulChar.map_nonunit χ ha]
  · intro H a
    by_cases ha : IsUnit a
    · exact gaussSum_eq_star_mul_of_isUnit χ ha
    · simp [H a ha, MulChar.map_nonunit χ ha]

end AnalyticNumberTheory.DirichletLFunctions
