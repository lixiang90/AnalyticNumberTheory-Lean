import AnalyticNumberTheory.DirichletLFunctions.CharacterHalfIntervals
import AnalyticNumberTheory.DirichletLFunctions.Characters
import Mathlib.Data.ZMod.Units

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

private theorem unit_square_annihilates_moment (ψ : DirichletCharacter ℤ q) (u : (ZMod q)ˣ) :
    ((u : ZMod q)^2 - 1) * ((characterResidueMoment ψ : ℤ) : ZMod q) = 0 := by
  let w := u ^ 2
  have hw : ψ (w : ZMod q) = 1 := by
    have h := congrArg (fun v : ℤˣ => (v : ℤ)) (Int.units_sq (Units.map ψ.toMonoidHom u))
    change ψ ((u : ZMod q)^2) = 1
    rw [map_pow]
    exact h
  have hc : ((characterResidueMoment ψ : ℤ) : ZMod q) = ∑ a : ZMod q, (ψ a : ZMod q) * a := by
    simp [characterResidueMoment, Int.cast_sum, Int.cast_mul]
  rw [hc, sub_mul, one_mul, sub_eq_zero]
  change (w : ZMod q) * _ = _
  rw [mul_sum]
  calc
    _ = ∑ a : ZMod q, (ψ ((w : ZMod q) * a) : ZMod q) * ((w : ZMod q) * a) := by
      apply sum_congr rfl
      intro a _
      rw [map_mul, hw, one_mul]
      ring
    _ = _ := Equiv.sum_comp w.mulLeft (fun a : ZMod q => (ψ a : ZMod q) * a)

private theorem divisor_annihilates_moment (ψ : DirichletCharacter ℤ q) {d : ℕ} (hd : d ∣ q)
    (a : ℕ) (ha : a.Coprime d) :
    (d : ℤ) ∣ ((a : ℤ)^2-1) * characterResidueMoment ψ := by
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime a ha)
  have h := congrArg (ZMod.castHom hd (ZMod d)) (unit_square_annihilates_moment ψ u)
  have he : ZMod.castHom hd (ZMod d) (u : ZMod q) = (a : ZMod d) :=
    (congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hu).trans (ZMod.coe_unitOfCoprime a ha)
  simp only [map_mul, map_sub, map_pow, map_one, map_intCast, map_zero, he] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_natCast] using h

/-- For every integer-valued character of positive level, its level divides
24 times the first moment of its least nonnegative residue representatives. -/
theorem level_dvd_twentyFour_mul_characterResidueMoment (ψ : DirichletCharacter ℤ q) :
    (q : ℤ) ∣ 24 * characterResidueMoment ψ := by
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne q)
  have hd : 2^e ∣ q := he ▸ dvd_mul_right _ _
  have hm' : m ∣ q := he ▸ dvd_mul_left _ _
  have h8 := divisor_annihilates_moment ψ hd 3 ((by decide : Nat.Coprime 3 2).pow_right e)
  have h3 := divisor_annihilates_moment ψ hm' 2 hm.coprime_two_left
  norm_num at h8 h3
  have h2 : ((2^e : ℕ) : ℤ) ∣ 24 * characterResidueMoment ψ := by
    convert dvd_mul_of_dvd_right h8 (3 : ℤ) using 1 <;> push_cast <;> ring
  have ho : (m : ℤ) ∣ 24 * characterResidueMoment ψ := by
    convert dvd_mul_of_dvd_right h3 (8 : ℤ) using 1 <;> ring
  rw [Int.natCast_dvd]
  conv_lhs => rw [he]
  exact (hm.coprime_two_left.pow_left e).mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp ho)

end AnalyticNumberTheory.DirichletLFunctions
