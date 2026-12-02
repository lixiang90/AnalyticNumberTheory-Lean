import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierInversion
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepParity

/-! # Sine and cosine expansions of primitive character sums

For an even primitive character only sines remain, and the constant
term is zero. For an odd primitive character the varying part is a
cosine series, and the integral mean supplies its constant term.
-/

noncomputable section

open Finset Filter Complex AnalyticNumberTheory.ExponentialSums
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- For a nonprincipal primitive even character the paired Gauss polynomial contains only sines. -/
theorem characterFourierPartialSum_even (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (H : ℕ) (y : ℝ) :
    characterFourierPartialSum χ H y = gaussSum χ 1 * ∑ n ∈ Ioc 0 H,
      star (χ n) * ((Real.sin (2*Real.pi*n*y)/(Real.pi*n) : ℝ) : ℂ) := by
  rw [characterFourierPartialSum, characterPrefixMean_eq_zero_of_even hne he, zero_add, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [gaussSum_eq_star_mul_of_isPrimitive hχ (-(n : ZMod q)),
    gaussSum_eq_star_mul_of_isPrimitive hχ (n : ZMod q), he.eval_neg, sine_harmonic_eq_phases]
  ring

/-- For an odd primitive character the paired Gauss polynomial is a cosine polynomial plus its mean. -/
theorem characterFourierPartialSum_odd (hχ : χ.IsPrimitive) (ho : χ.Odd) (H : ℕ) (y : ℝ) :
    characterFourierPartialSum χ H y = characterPrefixMean χ - gaussSum χ 1/I * ∑ n ∈ Ioc 0 H,
      star (χ n) * ((Real.cos (2*Real.pi*n*y)/(Real.pi*n) : ℝ) : ℂ) := by
  rw [characterFourierPartialSum, sub_eq_add_neg]
  congr 1
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [gaussSum_eq_star_mul_of_isPrimitive hχ (-(n : ZMod q)),
    gaussSum_eq_star_mul_of_isPrimitive hχ (n : ZMod q), ho.eval_neg, star_neg, cosine_harmonic_eq_phases]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The naturally ordered even-character sine expansion converges to the half-weighted sum for every y. -/
theorem tendsto_characterSineSeries_of_even (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (y : ℝ) :
    Tendsto (fun H : ℕ => gaussSum χ 1 * ∑ n ∈ Ioc 0 H,
      star (χ n) * ((Real.sin (2*Real.pi*n*y)/(Real.pi*n) : ℝ) : ℂ)) atTop
      (𝓝 (characterSummatoryMidpoint χ y)) :=
  (tendsto_characterFourierPartialSum hne y).congr fun H => characterFourierPartialSum_even hχ hne he H y

/-- The odd-character cosine expansion has constant term τ(χ)L(1,χ⁻¹)/(πi) and converges everywhere. -/
theorem tendsto_characterCosineSeries_of_odd (hχ : χ.IsPrimitive) (ho : χ.Odd) (y : ℝ) :
    Tendsto (fun H : ℕ => gaussSum χ 1*(χ⁻¹).LFunction 1/((Real.pi : ℂ)*I) - gaussSum χ 1/I *
      ∑ n ∈ Ioc 0 H, star (χ n) * ((Real.cos (2*Real.pi*n*y)/(Real.pi*n) : ℝ) : ℂ)) atTop
      (𝓝 (characterSummatoryMidpoint χ y)) := by
  have hne : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one, ho⟩
  rw [← characterPrefixMean_eq_gauss_mul_LFunction_of_odd hχ ho]
  exact (tendsto_characterFourierPartialSum hne y).congr fun H => characterFourierPartialSum_odd hχ ho H y

end AnalyticNumberTheory.DirichletLFunctions
