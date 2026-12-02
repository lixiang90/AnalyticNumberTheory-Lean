import AnalyticNumberTheory.DirichletLFunctions.RealCharacterChordProducts
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Polynomial representatives for quadratic cyclotomic chord ratios -/

noncomputable section

open Complex Finset Polynomial
open scoped Polynomial Classical ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- Geometric sum representing the quotient of the chords at va and at a. -/
def chordQuotientPolynomial (v a : (ZMod q)ˣ) : ℤ[X] :=
  ∑ j ∈ range (v : ZMod q).val, ((X : ℤ[X])^(a : ZMod q).val)^j

/-- Raising the standard additive character to a unit representative multiplies
its exponent by that unit. -/
theorem stdAddChar_val_pow (u a : (ZMod q)ˣ) :
    ZMod.stdAddChar (u : ZMod q)^(a : ZMod q).val = ZMod.stdAddChar ((u*a : (ZMod q)ˣ) : ZMod q) := by
  simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val, Units.val_mul, mul_comm] using
    (ZMod.stdAddChar.map_nsmul_eq_pow (a : ZMod q).val (u : ZMod q)).symm

/-- At every primitive root the geometric polynomial evaluates to a quotient
of two nonzero cyclotomic chords, also at composite level. -/
theorem eval_chordQuotientPolynomial (hq : 1 < q) (v a u : (ZMod q)ˣ) :
    ((chordQuotientPolynomial v a).map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u : ZMod q)) =
      (1-ZMod.stdAddChar ((u*v*a : (ZMod q)ˣ) : ZMod q)) /
      (1-ZMod.stdAddChar ((u*a : (ZMod q)ˣ) : ZMod q)) := by
  simp only [chordQuotientPolynomial, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
    eval_finsetSum, eval_pow, eval_X, stdAddChar_val_pow]
  rw [eq_div_iff (unit_cyclotomic_chord_ne_zero hq (u*a)), geom_sum_mul_neg, stdAddChar_val_pow]
  congr 2
  ac_rfl

/-- Opposite unit exponents have conjugate cyclotomic chords. -/
theorem unit_cyclotomic_chord_neg (a : (ZMod q)ˣ) :
    1-ZMod.stdAddChar ((-a : (ZMod q)ˣ) : ZMod q) = conj (1-ZMod.stdAddChar (a : ZMod q)) := by
  rw [map_sub, map_one, Units.val_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem eval_paired_chords (hq : 1 < q) (v u a : (ZMod q)ˣ) :
    (((chordQuotientPolynomial v a)*(chordQuotientPolynomial v (-a))).map (Int.castRingHom ℂ)).eval
        (ZMod.stdAddChar (u : ZMod q)) =
      (((‖1-ZMod.stdAddChar ((u*v*a : (ZMod q)ˣ) : ZMod q)‖ /
        ‖1-ZMod.stdAddChar ((u*a : (ZMod q)ˣ) : ZMod q)‖)^2 : ℝ) : ℂ) := by
  rw [Polynomial.map_mul, eval_mul, eval_chordQuotientPolynomial hq, eval_chordQuotientPolynomial hq,
    mul_neg, mul_neg, unit_cyclotomic_chord_neg, unit_cyclotomic_chord_neg, ← map_div₀, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div]

/-- The squared ratio of the two sign-class chord products, together with its
inverse at the other primitive roots, is represented by one integral polynomial.
Neither parity nor primitivity of the character is required. -/
theorem exists_polynomial_character_chord_ratio {χ : DirichletCharacter ℂ q}
    (hr : IsReal χ) (hn : χ ≠ 1) :
    ∃ P : ℤ[X], ∀ u : (ZMod q)ˣ,
      (P.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u : ZMod q)) =
        (((characterChordProduct χ (-(χ u)) / characterChordProduct χ (χ u))^2 : ℝ) : ℂ) := by
  obtain ⟨v,hv⟩ := exists_negative_character_unit hr hn
  have hq := three_le_level_of_ne_one hn
  let w (a : (ZMod q)ˣ) := ‖1-ZMod.stdAddChar (a : ZMod q)‖
  let P : ℤ[X] := ∏ a : (ZMod q)ˣ, if χ a = 1 then
    (chordQuotientPolynomial v a)*(chordQuotientPolynomial v (-a)) else 1
  refine ⟨P, fun u => ?_⟩
  calc
    _ = ((∏ a : (ZMod q)ˣ, if χ a = 1 then (w (u*v*a)/w (u*a))^2 else 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      simp only [P, Polynomial.map_prod, eval_prod]
      apply prod_congr rfl
      intro a _
      split_ifs
      · exact eval_paired_chords (by omega) v u a
      · simp
    _ = _ := by
      apply congrArg Complex.ofReal
      calc
        _ = ∏ a : (ZMod q)ˣ, ((if χ a = 1 then w ((u*v)*a) else 1) /
              (if χ a = 1 then w (u*a) else 1))^2 := by
          apply prod_congr rfl
          intro a _
          split_ifs <;> simp
        _ = ((∏ a : (ZMod q)ˣ, if χ a = 1 then w ((u*v)*a) else 1) /
             (∏ a : (ZMod q)ˣ, if χ a = 1 then w (u*a) else 1))^2 := by rw [prod_pow, prod_div_distrib]
        _ = _ := by
          rw [prod_character_class_mul χ (u*v) 1 w, prod_character_class_mul χ u 1 w]
          simp only [Units.val_mul,map_mul,hv,mul_neg_one,mul_one]
          rfl

end AnalyticNumberTheory.DirichletLFunctions
