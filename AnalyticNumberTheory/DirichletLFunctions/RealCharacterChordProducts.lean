import AnalyticNumberTheory.AnalyticTools.CyclotomicChordProducts
import AnalyticNumberTheory.DirichletLFunctions.ParityLogValues

/-! # Chord products of a real character of arbitrary level -/

noncomputable section

open Complex Finset
open scoped Classical
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- A unit belongs to exactly one of the two sign classes of a real character. -/
theorem real_character_unit_sign (hr : IsReal χ) (u : (ZMod q)ˣ) :
    χ (u : ZMod q) = 1 ∨ χ (u : ZMod q) = -1 :=
  ((isReal_iff_apply_mem χ).mp hr u).resolve_left (u.isUnit.map χ).ne_zero

/-- Every nonprincipal real character takes the value minus one on a unit. -/
theorem exists_negative_character_unit (hr : IsReal χ) (hn : χ ≠ 1) :
    ∃ u : (ZMod q)ˣ, χ (u : ZMod q) = -1 := by
  by_contra! h
  exact hn (MulChar.ext fun u => (real_character_unit_sign hr u).resolve_right (h u) |>.trans
    (MulChar.one_apply_coe u).symm)

/-- The chord with a unit exponent is nonzero for every level greater than one. -/
theorem unit_cyclotomic_chord_ne_zero (hq : 1 < q) (u : (ZMod q)ˣ) :
    1 - ZMod.stdAddChar (u : ZMod q) ≠ 0 := by
  letI : Fact (1 < q) := ⟨hq⟩
  exact sub_ne_zero.mpr fun he => u.ne_zero
    (ZMod.injective_stdAddChar (he.symm.trans ZMod.stdAddChar.map_zero_eq_one.symm))

/-- Product of chord lengths over the units on which the character takes ε. -/
def characterChordProduct (χ : DirichletCharacter ℂ q) (ε : ℂ) : ℝ :=
  ∏ u : (ZMod q)ˣ, if χ (u : ZMod q) = ε then ‖1-ZMod.stdAddChar (u : ZMod q)‖ else 1

/-- Every sign-class chord product is positive, including an empty product. -/
theorem characterChordProduct_pos (hq : 1 < q) (χ : DirichletCharacter ℂ q) (ε : ℂ) :
    0 < characterChordProduct χ ε := by
  apply prod_pos
  intro u _
  split_ifs
  · exact norm_pos_iff.mpr (unit_cyclotomic_chord_ne_zero hq u)
  · exact zero_lt_one

/-- Multiplication by a unit transports products between the corresponding
character classes, with an arbitrary multiplicative weight. -/
theorem prod_character_class_mul {M : Type*} [CommMonoid M] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) (ε : ℂ) (f : (ZMod q)ˣ → M) :
    (∏ a : (ZMod q)ˣ, if χ (a : ZMod q) = ε then f (u*a) else 1) =
      ∏ b : (ZMod q)ˣ, if χ (b : ZMod q) = χ u * ε then f b else 1 := by
  let F (b : (ZMod q)ˣ) := if χ (b : ZMod q) = χ u * ε then f b else 1
  calc
    _ = ∏ a : (ZMod q)ˣ, F (u*a) := by
      apply prod_congr rfl
      intro a _
      simp only [F, Units.val_mul, map_mul, mul_right_inj' (u.isUnit.map χ).ne_zero]
    _ = _ := Equiv.prod_comp (Equiv.mulLeft u) F

private theorem real_signed_log_chords (hr : IsReal χ) (hq : 1 < q) :
    ∑ a : ZMod q, χ a * (Real.log (2*Real.sin (cyclotomicHalfAngle a)) : ℂ) =
      ((Real.log (characterChordProduct χ 1 / characterChordProduct χ (-1)) : ℝ) : ℂ) := by
  let w (a : (ZMod q)ˣ) := ‖1-ZMod.stdAddChar (a:ZMod q)‖
  have hw (a : (ZMod q)ˣ) : 0 < w a := norm_pos_iff.mpr (unit_cyclotomic_chord_ne_zero hq a)
  have hs : ∀ a : (ZMod q)ˣ, w a = 2*Real.sin (cyclotomicHalfAngle (a:ZMod q)) := by
    letI : Fact (1 < q) := ⟨hq⟩
    intro a
    simpa only [w,cyclotomicHalfAngle,ZMod.natCast_zmod_val] using
      norm_one_sub_stdAddChar_nat (q:=q) (n:=(a:ZMod q).val) (mem_Ico.mpr ⟨ZMod.val_pos.mpr a.ne_zero,(a:ZMod q).val_lt⟩)
  have hlog (ε : ℂ) : Real.log (characterChordProduct χ ε) =
      ∑ u : (ZMod q)ˣ, if χ (u : ZMod q) = ε then Real.log (w u) else 0 := by
    unfold characterChordProduct
    rw [Real.log_prod (fun a _ => by split_ifs; exact (hw a).ne'; exact one_ne_zero)]
    apply sum_congr rfl
    intro a _
    split_ifs <;> simp [w]
  rw [Real.log_div (characterChordProduct_pos hq χ 1).ne' (characterChordProduct_pos hq χ (-1)).ne',
    hlog,hlog,← sum_sub_distrib,Complex.ofReal_sum]
  symm
  apply Fintype.sum_of_injective (fun u : (ZMod q)ˣ => (u:ZMod q)) Units.val_injective
  · intro t ht
    have hn : ¬IsUnit t := fun h => ht ⟨h.unit,h.unit_spec⟩
    rw [MulChar.map_nonunit χ hn,zero_mul]
  · intro u
    rw [← hs u]
    rcases real_character_unit_sign hr u with h | h <;> norm_num [h]

/-- For an even nonprincipal real primitive character the absolute logarithm
of the ratio of the two chord products equals √q times the norm of L(1,χ). -/
theorem even_real_primitive_log_chord_ratio (hr : IsReal χ) (hn : χ ≠ 1)
    (hp : χ.IsPrimitive) (he : χ.Even) :
    |Real.log (characterChordProduct χ 1 / characterChordProduct χ (-1))| =
      Real.sqrt q * ‖χ.LFunction 1‖ := by
  have hq := three_le_level_of_ne_one hn
  have hself : χ⁻¹ = χ := by rw [← star_char_eq_inv]; exact (isReal_iff_star_eq χ).mp hr
  have h := congrArg norm (LFunction_one_even_eq_log_sine hp hn he)
  rw [hself, real_signed_log_chords hr (by omega), norm_div, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, norm_gaussSum_one_of_isPrimitive hp] at h
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))
  rw [eq_div_iff hs.ne'] at h
  simpa only [mul_comm (Real.sqrt q)] using h.symm

end AnalyticNumberTheory.DirichletLFunctions
