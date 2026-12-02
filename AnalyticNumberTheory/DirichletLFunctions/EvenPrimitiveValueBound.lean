import AnalyticNumberTheory.DirichletLFunctions.CyclotomicChordQuotients
import AnalyticNumberTheory.AnalyticTools.CyclotomicResultants
import AnalyticNumberTheory.DirichletLFunctions.RealZeroValueBound

/-! # Uniform arithmetic separation for even real primitive characters -/

noncomputable section

open Complex Real Polynomial
open scoped Polynomial
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The chord-product ratio of a nonprincipal real character is either one
or has absolute logarithm at least (log 2)/2. -/
theorem character_chord_ratio_log_gap (hr : IsReal χ) (hn : χ ≠ 1) :
    let R := characterChordProduct χ 1 / characterChordProduct χ (-1)
    R = 1 ∨ Real.log 2/2 ≤ |Real.log R| := by
  intro R
  by_cases hR : R = 1
  · exact Or.inl hR
  right
  let ι := Int.castRingHom ℂ
  have hq := three_le_level_of_ne_one hn
  have hp : 0 < R := div_pos (characterChordProduct_pos (by omega) χ _) (characterChordProduct_pos (by omega) χ _)
  obtain ⟨P,H⟩ := exists_polynomial_character_chord_ratio hr hn
  let Q : ℤ[X] := P-1
  have hv (u : (ZMod q)ˣ) : ∃ x : ℝ, (x=R ∨ x=R⁻¹) ∧
      (Q.map ι).eval (ZMod.stdAddChar (u:ZMod q)) = ((x^2-1 : ℝ) : ℂ) := by
    dsimp only [Q,ι]
    rw [Polynomial.map_sub, Polynomial.map_one, eval_sub, eval_one, H]
    rcases real_character_unit_sign hr u with hu | hu
    · refine ⟨R⁻¹,Or.inr rfl,?_⟩
      simp [R, hu, inv_div]
    · refine ⟨R,Or.inl rfl,?_⟩
      simp [R, hu]
  have hxpos {x : ℝ} (h : x=R ∨ x=R⁻¹) : 0 < x := h.elim (fun e => e ▸ hp) (fun e => e ▸ inv_pos.mpr hp)
  have hnon (u : (ZMod q)ˣ) : (Q.map ι).eval (ZMod.stdAddChar (u:ZMod q)) ≠ 0 := by
    obtain ⟨x,hx,he⟩ := hv u
    have hne : x ≠ 1 := hx.elim (fun e => e ▸ hR) (fun e => e ▸ inv_ne_one.mpr hR)
    rw [he, Complex.ofReal_ne_zero]
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with he | he
    · exact hne he
    · linarith only [hxpos hx,he]
  obtain ⟨u,hu⟩ := exists_unit_one_le_norm_cyclotomic_eval Q hnon
  obtain ⟨x,hx,he⟩ := hv u
  change 1 ≤ ‖(Q.map ι).eval _‖ at hu
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hu
  have hx2 : 2 ≤ x^2 := by
    by_contra! h
    exact (not_lt_of_ge hu) (abs_lt.mpr ⟨by nlinarith only [sq_pos_of_pos (hxpos hx)],by linarith only [h]⟩)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hx2
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  rcases hx with rfl | rfl
  · linarith only [hl,le_abs_self (Real.log R)]
  · rw [Real.log_inv] at hl
    linarith only [hl,neg_le_abs (Real.log R)]

/-- The value at one of any even, nonprincipal, real primitive character
is at least (log 2)/(2√q). -/
theorem even_real_primitive_value_lower_bound (hr : IsReal χ) (hn : χ ≠ 1)
    (hp : χ.IsPrimitive) (he : χ.Even) :
    Real.log 2/(2*Real.sqrt q) ≤ (χ.LFunction 1).re := by
  have hx := even_real_primitive_log_chord_ratio hr hn hp he
  have hl := LFunction_one_pos_of_isReal hn hr
  have him : (χ.LFunction 1).im=0 := by simpa using LFunction_real_im_zero hn hr 1
  rw [← Complex.abs_re_eq_norm.mpr him, abs_of_pos hl] at hx
  have hq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))
  rcases character_chord_ratio_log_gap hr hn with h | h
  · rw [h,Real.log_one,abs_zero] at hx
    exact False.elim ((mul_pos hq hl).ne' hx.symm)
  · rw [hx] at h
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]

end AnalyticNumberTheory.DirichletLFunctions
