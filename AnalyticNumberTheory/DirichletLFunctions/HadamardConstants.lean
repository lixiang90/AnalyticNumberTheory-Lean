import AnalyticNumberTheory.DirichletLFunctions.ConductorCompletion
import AnalyticNumberTheory.DirichletLFunctions.CharacterZeroSymmetry

/-! # The real part of the primitive Hadamard constant -/

noncomputable section

open Complex Real Set
open scoped ComplexConjugate
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Conjugating the character conjugates the logarithmic derivative of the symmetric
completion. In particular the linear Hadamard constants are conjugates. -/
theorem logDeriv_characterXi_star_conj (hn : χ ≠ 1) (s : ℂ) :
    logDeriv (characterXi (star χ)) (conj s) = conj (logDeriv (characterXi χ) s) := by
  have he : characterXi (star χ) = conj ∘ characterXi χ ∘ conj := by
    ext z
    simpa using characterXi_star_conj hn (conj z)
  simp only [logDeriv_apply,he,deriv_conj_conj,Function.comp_apply,Complex.conj_conj,map_div₀]

/-- The logarithmic derivatives at one and zero are negatives of complex conjugates. -/
theorem logDeriv_characterXi_one (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    logDeriv (characterXi χ) 1 = -conj (logDeriv (characterXi χ) 0) := by
  have hn := isPrimitive_ne_one hp hq
  have hp' := isPrimitive_star hp
  have h0 := completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp' hq (s:=0) (by simp)
  have h1 := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (s:=1) (Or.inl hn) (by simp)
  have hr := logDeriv_completedLFunction_reflect hp hq h0
  rw [sub_zero] at hr
  have he := logDeriv_characterXi_star_conj hn 0
  rw [map_zero,logDeriv_characterXi (isPrimitive_ne_one hp' hq) h0] at he
  rw [logDeriv_characterXi hn h1,hr,←he]
  ring

/-- The real parts of the reciprocal zeros are positive and summable, even though
the sum of absolute values of the reciprocals diverges. -/
theorem PrimitiveZeroEnumeration.summable_re_inv (Z : PrimitiveZeroEnumeration χ) (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    Summable (fun n => ((Z.zero n)⁻¹).re) := by
  have h2 : Summable (fun n => (‖Z.zero n‖^2)⁻¹) := by
    simpa only [Real.rpow_neg (norm_nonneg _),Real.rpow_two] using Z.summable_inv_rpow hp hq (p:=2) (by norm_num)
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h2
  · rw [Complex.inv_re]; exact div_nonneg (Z.mem_strip n).1.le (Complex.normSq_nonneg _)
  · rw [Complex.inv_re,Complex.normSq_eq_norm_sq,←one_div]
    exact div_le_div_of_nonneg_right (Z.mem_strip n).2.1.le (sq_nonneg _)

/-- For the conductor-normalized completion the real part of B = ξ'(0)/ξ(0) equals the
negative sum of the real parts of the reciprocal zeros, and is strictly negative. -/
theorem exists_characterXi_hadamard_constant (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ Z : PrimitiveZeroEnumeration χ,
      (logDeriv (characterXi χ) 0).re = -(∑' n, ((Z.zero n)⁻¹).re) ∧
      (logDeriv (characterXi χ) 0).re < 0 ∧
      ∀ s : ℂ, characterXi χ s ≠ 0 →
        logDeriv (characterXi χ) s = logDeriv (characterXi χ) 0 + ∑' n, centeredPole (Z.zero n) s := by
  obtain ⟨Z,_,H⟩ := exists_characterXi_hadamard hp hq
  let f (ρ : ℂ) := (ρ⁻¹).re
  have hR : Summable (fun n => f (Z.zero n)) := Z.summable_re_inv hp hq
  have h2 : Summable (fun n => (‖Z.zero n‖^2)⁻¹) := by
    simpa only [Real.rpow_neg (norm_nonneg _),Real.rpow_two] using Z.summable_inv_rpow hp hq (p:=2) (by norm_num)
  have hP := summable_centeredPole Z.zero_ne_zero Z.finite_norm_le h2 1
  have hreal := Complex.hasSum_re hP.hasSum
  have hne (n : ℕ) : (1:ℂ) ≠ Z.zero n := by
    intro e; have hh := (Z.mem_strip n).2.1; simp [←e] at hh
  have hf (ρ : ℂ) : f (1-conj ρ) = ((1-ρ)⁻¹).re := by
    dsimp only [f]
    rw [show (1-conj ρ)⁻¹ = conj ((1-ρ)⁻¹) by simp,Complex.conj_re]
  have hc (n : ℕ) : (centeredPole (Z.zero n) 1).re = f (1-conj (Z.zero n))+f (Z.zero n) := by
    rw [centeredPole_eq (Z.zero_ne_zero n) (hne n),add_re,hf]; simp only [one_div,f]
  have hS : Summable (fun n => f (1-conj (Z.zero n))) := (hreal.summable.sub hR).congr (fun n => by
    change (centeredPole (Z.zero n) 1).re-f (Z.zero n) = _
    rw [hc]; abel)
  have hZ := Z.tsum_reflect hp hq hR hS
  have hsum := (hreal.congr_fun (fun n => (hc n).symm)).tsum_eq
  rw [hS.tsum_add hR,hZ,←two_mul] at hsum
  have hX1 : characterXi χ 1 ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (s:=1) (Or.inl (isPrimitive_ne_one hp hq)) (by simp))
  have hB := congrArg Complex.re (H 1 hX1)
  rw [logDeriv_characterXi_one hp hq,neg_re,Complex.conj_re,add_re] at hB
  have he : (logDeriv (characterXi χ) 0).re = -(∑' n, f (Z.zero n)) := by linarith only [hsum,hB]
  have hfpos (n : ℕ) : 0 < f (Z.zero n) := by
    dsimp [f]; rw [Complex.inv_re]
    exact div_pos (Z.mem_strip n).1 (Complex.normSq_pos.mpr (Z.zero_ne_zero n))
  refine ⟨Z,he,?_,H⟩
  rw [he]; exact neg_lt_zero.mpr (hR.tsum_pos (fun n => (hfpos n).le) 0 (hfpos 0))

end AnalyticNumberTheory.DirichletLFunctions
