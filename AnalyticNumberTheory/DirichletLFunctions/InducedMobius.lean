import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Möbius exclusion for induced Dirichlet characters

The quotient of the level by the conductor contributes an elementary
coprimality indicator. Expanding it over its divisors relates sums of
an induced character to sums of its primitive character.
-/

noncomputable section

open Finset
open scoped ArithmeticFunction.Moebius Classical

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Möbius weights on divisors common to x and r sum to the indicator of coprimality. -/
theorem moebius_common_divisor_sum {r : ℕ} (hr_pos : 0 < r) (x : ℕ) :
    (∑ k ∈ r.divisors, if k ∣ x then (μ k : ℂ) else 0) = if x.Coprime r then 1 else 0 := by
  have hsub : ∑ k ∈ r.divisors, (if k ∣ x then (μ k : ℂ) else 0) =
      ∑ k ∈ (Nat.gcd x r).divisors, (μ k : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hkr, _⟩, hkx⟩
      exact ⟨⟨hkx, hkr⟩, fun h0 ↦ hr_pos.ne' (Nat.gcd_eq_zero_iff.mp h0).2⟩
    · rintro ⟨⟨hkx, hkr⟩, _⟩
      exact ⟨⟨hkr, hr_pos.ne'⟩, hkx⟩
  rw [hsub]
  have hmu : (∑ k ∈ (Nat.gcd x r).divisors, μ k) =
      if Nat.gcd x r = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply]
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hmuC : (∑ k ∈ (Nat.gcd x r).divisors, (μ k : ℂ)) =
      if Nat.Coprime x r then 1 else 0 := by
    have := congrArg (Int.cast (R := ℂ)) hmu
    push_cast at this
    simpa [Nat.Coprime] using this
  exact hmuC

/-- The inducing primitive character times the Möbius exclusion at the quotient of levels recovers the character. -/
theorem character_eq_primitive_mul_moebius {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℕ) :
    χ x = χ.primitiveCharacter x *
      ∑ k ∈ (q / χ.conductor).divisors, if k ∣ x then (μ k : ℂ) else 0 := by
  let d := χ.conductor
  let r := q / d
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hq_eq : q = d * r := (Nat.mul_div_cancel' hd_dvd).symm
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd_dvd)
    (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  rw [moebius_common_divisor_sum hr_pos x]
  split_ifs with hxr
  · rw [mul_one]
    by_cases hxd : Nat.Coprime x d
    · have hxq : Nat.Coprime x q := by
        rw [hq_eq]
        exact Nat.Coprime.mul_right hxd hxr
      have hx_int : χ ((x : ℤ) : ZMod q) = χ.primitiveCharacter ((x : ℤ) : ZMod d) :=
        (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hxq)).symm
      simpa using hx_int
    · have hxq : ¬ Nat.Coprime x q := fun h ↦ hxd (h.coprime_dvd_right hd_dvd)
      have h1 : χ x = 0 := by
        rw [← Int.cast_natCast x, χ.apply_eq_zero_iff]
        exact mt Nat.isCoprime_iff_coprime.mp hxq
      have h2 : χ.primitiveCharacter x = 0 := by
        rw [← Int.cast_natCast x, χ.primitiveCharacter.apply_eq_zero_iff]
        exact mt Nat.isCoprime_iff_coprime.mp hxd
      rw [h1, h2]
  · have hxq : ¬ Nat.Coprime x q := by
      intro h
      exact hxr (h.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd))
    have h1 : χ x = 0 := by
      rw [← Int.cast_natCast x, χ.apply_eq_zero_iff]
      exact mt Nat.isCoprime_iff_coprime.mp hxq
    simp [h1]

end AnalyticNumberTheory.DirichletLFunctions
