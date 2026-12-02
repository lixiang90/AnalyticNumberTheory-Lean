import AnalyticNumberTheory.DirichletLFunctions.CharacterHalfIntervals
import Mathlib.Data.ZMod.Units

/-! # Signed multiplication of a character first moment -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Multiplication by a unit leaves the reduced first moment invariant after
multiplication by the unit and its character value. -/
theorem characterResidueMoment_unit_congruence (ψ : DirichletCharacter ℤ q) (u : (ZMod q)ˣ) :
    (((ψ u : ℤ) : ZMod q)*(u : ZMod q)-1) * ((characterResidueMoment ψ : ℤ) : ZMod q) = 0 := by
  have hc : ((characterResidueMoment ψ : ℤ) : ZMod q) = ∑ a : ZMod q, (ψ a : ZMod q)*a := by
    simp [characterResidueMoment,Int.cast_sum,Int.cast_mul]
  rw [hc,sub_mul,one_mul,sub_eq_zero,mul_sum]
  calc
    _ = ∑ a : ZMod q, (ψ ((u : ZMod q)*a) : ZMod q) * ((u : ZMod q)*a) := by
      apply sum_congr rfl
      intro a _
      rw [map_mul,Int.cast_mul]
      ring
    _ = _ := Equiv.sum_comp u.mulLeft (fun a : ZMod q => (ψ a : ZMod q)*a)

private theorem exists_sign_local_annihilator (ψ : DirichletCharacter ℤ q) {d : ℕ}
    (hd : d ∣ q) (a : ℕ) (ha : a.Coprime d) :
    ∃ ε : ℤ, (ε=1 ∨ ε=-1) ∧ (d:ℤ) ∣ (ε*(a:ℤ)-1)*characterResidueMoment ψ := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime a ha)
  refine ⟨ψ u,Int.isUnit_eq_one_or (u.isUnit.map ψ),?_⟩
  have h := congrArg (ZMod.castHom hd (ZMod d)) (characterResidueMoment_unit_congruence ψ u)
  have he : ZMod.castHom hd (ZMod d) (u : ZMod q) = (a : ZMod d) :=
    (congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hu).trans (ZMod.coe_unitOfCoprime a ha)
  simp only [map_mul,map_sub,map_one,map_intCast,map_zero,he] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] using h

/-- The level of every integral Dirichlet character divides twelve times
its first moment. The odd part contributes 3 and the dyadic part contributes 4. -/
theorem level_dvd_twelve_mul_characterResidueMoment (ψ : DirichletCharacter ℤ q) :
    (q : ℤ) ∣ 12 * characterResidueMoment ψ := by
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne q)
  have hd : 2^e ∣ q := he ▸ dvd_mul_right _ _
  have hm' : m ∣ q := he ▸ dvd_mul_left _ _
  obtain ⟨s,hs,H⟩ := exists_sign_local_annihilator ψ hd 3 ((by decide : Nat.Coprime 3 2).pow_right e)
  obtain ⟨t,ht,J⟩ := exists_sign_local_annihilator ψ hm' 2 hm.coprime_two_left
  have h2 : ((2^e : ℕ):ℤ) ∣ 12*characterResidueMoment ψ := by
    rcases hs with rfl | rfl
    · convert dvd_mul_of_dvd_right H (6:ℤ) using 1 <;> ring
    · convert dvd_mul_of_dvd_right H (-3:ℤ) using 1 <;> ring
  have ho : (m:ℤ) ∣ 12*characterResidueMoment ψ := by
    rcases ht with rfl | rfl
    · convert dvd_mul_of_dvd_right J (12:ℤ) using 1 <;> ring
    · convert dvd_mul_of_dvd_right J (-4:ℤ) using 1 <;> ring
  rw [Int.natCast_dvd]
  conv_lhs => rw [he]
  exact (hm.coprime_two_left.pow_left e).mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp ho)

end AnalyticNumberTheory.DirichletLFunctions
