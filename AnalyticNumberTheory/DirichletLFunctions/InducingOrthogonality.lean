import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import AnalyticNumberTheory.DirichletLFunctions.Characters

/-! # Orthogonality of primitive inducers on a common residue ring

Evaluation of the primitive character at a residue modulo the original
level retains values at nonunits of that level. Units of the original
ring act on the lifted function through the original character.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools
open scoped Classical ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ}

/-- Evaluate the inducing primitive character after reducing a residue to the conductor. -/
def inducingValue (χ : DirichletCharacter ℂ q) (a : ZMod q) : ℂ :=
  χ.primitiveCharacter (ZMod.castHom χ.conductor_dvd_level (ZMod χ.conductor) a)

/-- On natural representatives the residue function agrees with evaluation at the conductor. -/
@[simp]
theorem inducingValue_natCast (χ : DirichletCharacter ℂ q) (n : ℕ) :
    inducingValue χ (n : ZMod q) = χ.primitiveCharacter n := by
  simp [inducingValue]

/-- Multiplication by a unit of the ambient level scales the inducing value by χ(u). -/
theorem inducingValue_unit_mul (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (a : ZMod q) :
    inducingValue χ ((u : ZMod q)*a) = χ u * inducingValue χ a := by
  have hu := χ.primitiveCharacter.changeLevel_eq_cast_of_dvd χ.conductor_dvd_level u
  rw [χ.changeLevel_primitiveCharacter] at hu
  simp only [inducingValue, map_mul, ZMod.castHom_apply, hu]

variable [NeZero q]

/-- Distinct characters of the ambient level have orthogonal primitive inducers over its full period. -/
theorem sum_inducingValue_mul_conj_of_ne {χ ψ : DirichletCharacter ℂ q} (h : χ ≠ ψ) :
    ∑ a : ZMod q, inducingValue χ a * conj (inducingValue ψ a) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod q)ˣ, χ u ≠ ψ u := by
    by_contra! H
    exact h (MulChar.ext H)
  let F (a : ZMod q) := inducingValue χ a * conj (inducingValue ψ a)
  have hunit : conj (ψ u) * ψ u = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, ψ.unit_norm_eq_one]
    norm_num
  have hsep : χ u * conj (ψ u) ≠ 1 := by
    intro he
    apply hu
    calc χ u = (χ u * conj (ψ u))*ψ u := by rw [mul_assoc, hunit, mul_one]
         _ = ψ u := by rw [he, one_mul]
  have hscale (a : ZMod q) : (χ u * conj (ψ u))*F a = F ((u : ZMod q)*a) := by
    simp only [F, inducingValue_unit_mul, map_mul]
    ring
  have hs : (χ u * conj (ψ u))*(∑ a, F a) = ∑ a, F a := by
    rw [mul_sum]
    simp_rw [hscale]
    exact u.mulLeft_bijective.sum_comp F
  exact (mul_eq_zero.mp (show (χ u * conj (ψ u)-1)*(∑ a, F a) = 0 by
    rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr hsep)

/-- The squared length of an inducer with conductor d is (q/d)φ(d). -/
theorem sum_inducingValue_mul_conj_self (χ : DirichletCharacter ℂ q) :
    ∑ a : ZMod q, inducingValue χ a * conj (inducingValue χ a) =
      ((q/χ.conductor : ℕ) : ℂ)*χ.conductor.totient := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let F (n : ℕ) := χ.primitiveCharacter n * conj (χ.primitiveCharacter n)
  have hper : Function.Periodic F χ.conductor := fun n => by simp [F]
  calc
    _ = ∑ n ∈ range q, F n := by rw [sum_residues_eq_range]; simp [F]
    _ = (q/χ.conductor) • ∑ n ∈ range χ.conductor, F n := by
      convert sum_range_full_periods hper (q/χ.conductor) using 2
      rw [Nat.div_mul_cancel χ.conductor_dvd_level]
    _ = _ := by
      change (q/χ.conductor) • (∑ n ∈ range χ.conductor, χ.primitiveCharacter n * star (χ.primitiveCharacter n)) = _
      simp only [sum_range_mul_conj_eq, ↓reduceIte, nsmul_eq_mul]

end AnalyticNumberTheory.DirichletLFunctions
