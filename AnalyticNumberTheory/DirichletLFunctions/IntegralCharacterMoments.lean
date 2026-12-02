import AnalyticNumberTheory.DirichletLFunctions.SignedCharacterMoments
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Integral models and divisibility of real character moments -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} {χ : DirichletCharacter ℂ q}

private theorem cast_floor_value (hr : IsReal χ) (a : ZMod q) :
    (⌊(χ a).re⌋ : ℤ) = (χ a : ℂ) := by
  rcases (isReal_iff_apply_mem χ).mp hr a with h | h | h <;> norm_num [h]

/-- A real character takes integer values, and these values form a Dirichlet
character of the same level. -/
def integralCharacter (hr : IsReal χ) : DirichletCharacter ℤ q where
  toFun a := ⌊(χ a).re⌋
  map_one' := by simp
  map_mul' a b := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, cast_floor_value hr, cast_floor_value hr, cast_floor_value hr, map_mul]
  map_nonunit' a ha := by simp [χ.map_nonunit ha]

/-- Casting the integral model back to the complex numbers recovers each
value of the given real character. -/
@[simp] theorem integralCharacter_cast (hr : IsReal χ) (a : ZMod q) :
    ((integralCharacter hr a : ℤ) : ℂ) = χ a := cast_floor_value hr a

variable [NeZero q]

/-- For every integer-valued character of positive level, its level divides
24 times the first moment of its least nonnegative residue representatives. -/
theorem level_dvd_twentyFour_mul_characterResidueMoment (ψ : DirichletCharacter ℤ q) :
    (q : ℤ) ∣ 24 * characterResidueMoment ψ := by
  convert dvd_mul_of_dvd_right (level_dvd_twelve_mul_characterResidueMoment ψ) (2:ℤ) using 1
  ring

end AnalyticNumberTheory.DirichletLFunctions
