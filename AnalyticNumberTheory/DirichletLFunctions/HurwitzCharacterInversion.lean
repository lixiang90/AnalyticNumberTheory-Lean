import AnalyticNumberTheory.DirichletLFunctions.Characters
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Dirichlet L-functions and Hurwitz zeta at rational shifts

Grouping terms by residue gives the forward transformation. Character
orthogonality inverts it at every unit residue of the modulus.
-/

noncomputable section

open Finset HurwitzZeta
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The finite Hurwitz-zeta expansion of a Dirichlet L-function. -/
theorem LFunction_eq_sum_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ.LFunction s = (q : ℂ)^(-s) * ∑ a : ZMod q, χ a * hurwitzZeta (ZMod.toAddCircle a) s :=
  rfl

/-- At a reduced residue, character orthogonality recovers the individual Hurwitz zeta value. -/
theorem hurwitzZeta_eq_sum_LFunction {a : ZMod q} (ha : IsUnit a) (s : ℂ) :
    hurwitzZeta (ZMod.toAddCircle a) s =
      ((q : ℂ)^s / q.totient) * ∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction s := by
  let Z (b : ZMod q) := hurwitzZeta (ZMod.toAddCircle b) s
  have h : (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction s) =
      (q : ℂ)^(-s) * ((q.totient : ℂ)*Z a) := by
    simp_rw [LFunction_eq_sum_hurwitzZeta, mul_left_comm (star (_ : ℂ)) ((q : ℂ)^(-s))]
    rw [← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ b : ZMod q, (∑ χ : DirichletCharacter ℂ q, χ b * star (χ a)) * Z b := by
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun χ _ => by dsimp only [Z]; ring
      _ = _ := by
        simp_rw [sum_chars_mul_conj_eq _ ha]
        simp [ite_mul]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [h, Complex.cpow_neg]
  dsimp only [Z]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hq), hφ]

end AnalyticNumberTheory.DirichletLFunctions
