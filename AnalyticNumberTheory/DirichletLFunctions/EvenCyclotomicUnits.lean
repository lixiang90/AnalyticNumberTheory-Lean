import AnalyticNumberTheory.DirichletLFunctions.CyclotomicChordQuotients

/-! # Positive cyclotomic products for even real characters -/

noncomputable section

open Complex Finset Polynomial
open scoped Polynomial Classical ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- At level q>2, a product over all units with conjugate factors at opposite
exponents is a nonnegative real number. -/
theorem unit_product_eq_norm_of_conjugation (hq : 2 < q) (f : (ZMod q)ˣ → ℂ)
    (hf : ∀ a, f (-a) = conj (f a)) :
    (∏ a, f a) = ((‖∏ a, f a‖ : ℝ) : ℂ) := by
  letI : Fact (2 < q) := ⟨hq⟩
  let low (a : (ZMod q)ˣ) := (a : ZMod q).val < ((-a : (ZMod q)ˣ) : ZMod q).val
  let F (a : (ZMod q)ˣ) := if low a then f a else 1
  have hne (a : (ZMod q)ˣ) : (a : ZMod q).val ≠ ((-a : (ZMod q)ˣ) : ZMod q).val := by
    intro h
    have hu : a = -a := Units.ext (ZMod.val_injective _ h)
    have H := congrArg (fun b : (ZMod q)ˣ => ((b*a⁻¹ : (ZMod q)ˣ) : ZMod q)) hu
    apply ZMod.neg_one_ne_one (n:=q)
    simpa using H.symm
  have hlow (a : (ZMod q)ˣ) : low (-a) ↔ ¬low a := by
    dsimp only [low]
    rw [neg_neg,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hne a).symm⟩
  have he (a : (ZMod q)ˣ) : F a * conj (F (-a)) = f a := by
    by_cases ha : low a
    · have hn : ¬low (-a) := fun h => (hlow a).mp h ha
      simp [F,ha,hn]
    · simp [F,ha,(hlow a).mpr ha,hf]
  let Z := ∏ a, F a
  have hp : (∏ a, f a) = ((‖Z‖^2 : ℝ) : ℂ) := by
    calc
      _ = ∏ a, F a * conj (F (-a)) := prod_congr rfl fun a _ => (he a).symm
      _ = Z*conj Z := by
        rw [prod_mul_distrib,← map_prod]
        exact congrArg (fun z => Z * conj z) (Equiv.prod_comp (Equiv.neg ((ZMod q)ˣ)) F)
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hp,Complex.norm_of_nonneg (sq_nonneg _)]

/-- For even real characters the ratio itself and its inverse, without
squaring, are values of a single integral polynomial at the primitive roots. -/
theorem exists_polynomial_even_chord_ratio {χ : DirichletCharacter ℂ q}
    (hr : IsReal χ) (hn : χ ≠ 1) (he : χ.Even) :
    ∃ P : ℤ[X], ∀ u : (ZMod q)ˣ,
      (P.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u : ZMod q)) =
        ((characterChordProduct χ (-(χ u)) / characterChordProduct χ (χ u) : ℝ) : ℂ) := by
  obtain ⟨v,hv⟩ := exists_negative_character_unit hr hn
  have hq := three_le_level_of_ne_one hn
  let w (a : (ZMod q)ˣ) := ‖1-ZMod.stdAddChar (a : ZMod q)‖
  let P : ℤ[X] := ∏ a : (ZMod q)ˣ, if χ a = 1 then chordQuotientPolynomial v a else 1
  refine ⟨P,fun u => ?_⟩
  let g (a : (ZMod q)ˣ) := if χ a = 1 then (1-ZMod.stdAddChar ((u*v*a : (ZMod q)ˣ) : ZMod q)) /
      (1-ZMod.stdAddChar ((u*a : (ZMod q)ˣ) : ZMod q)) else 1
  have hg (a : (ZMod q)ˣ) : g (-a) = conj (g a) := by
    have ha : χ ((-a : (ZMod q)ˣ) : ZMod q) = χ a := by rw [Units.val_neg,he.eval_neg]
    dsimp only [g]
    rw [ha]
    split_ifs
    · rw [mul_neg,mul_neg,unit_cyclotomic_chord_neg,unit_cyclotomic_chord_neg,map_div₀]
    · exact (map_one _).symm
  have H : (P.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u:ZMod q)) = ∏ a, g a := by
    simp only [P,Polynomial.map_prod, eval_prod]
    apply prod_congr rfl
    intro a _
    dsimp only [g]
    split_ifs
    · exact eval_chordQuotientPolynomial (by omega) v a u
    · simp
  rw [H,unit_product_eq_norm_of_conjugation hq g hg,norm_prod]
  apply congrArg Complex.ofReal
  calc
    _ = ∏ a : (ZMod q)ˣ, (if χ a = 1 then w ((u*v)*a) else 1) /
          (if χ a = 1 then w (u*a) else 1) := by
      apply prod_congr rfl
      intro a _
      dsimp only [g]
      split_ifs <;> simp [w]
    _ = _ := by
      rw [prod_div_distrib,prod_character_class_mul χ (u*v) 1 w,prod_character_class_mul χ u 1 w]
      simp only [Units.val_mul,map_mul,hv,mul_neg_one,mul_one]
      rfl

end AnalyticNumberTheory.DirichletLFunctions
