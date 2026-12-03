import AnalyticNumberTheory.DirichletLFunctions.Characters
import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

/-! # Passing character approximations to individual residue classes -/

noncomputable section

open Complex Finset
open scoped Classical
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The normalized Fourier coefficient of a family of character values at the
residue class a modulo q. -/
def characterClassAverage (q a : ℕ) [NeZero q] (F : DirichletCharacter ℂ q → ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a)*F χ

/-- A uniform bound on a family indexed by all characters is preserved by its
normalized character average, including at modulus one. -/
theorem norm_inv_totient_character_sum_le {q : ℕ} [NeZero q] (a : ℕ)
    (F : DirichletCharacter ℂ q → ℂ) {B : ℝ} (hB : ∀ χ, ‖F χ‖ ≤ B) :
    ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a)*F χ‖ ≤ B := by
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, star (χ a)*F χ‖ ≤ (q.totient : ℝ)*B := calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖star (χ a)*F χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := sum_le_sum fun χ _ => by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod q))).trans (hB χ)
    _ = _ := by simp [card_dirichletCharacter_eq_totient]
  rw [norm_mul,norm_inv,← Complex.ofReal_natCast,Complex.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)).trans_eq (by field_simp)

/-- Subtraction commutes with the normalized character average. -/
theorem characterClassAverage_sub {q : ℕ} [NeZero q] (a : ℕ) (F G : DirichletCharacter ℂ q → ℂ) :
    characterClassAverage q a (fun χ => F χ-G χ) =
      characterClassAverage q a F-characterClassAverage q a G := by
  simp only [characterClassAverage,mul_sub,sum_sub_distrib]

/-- A single contributing character receives its conjugate value at a divided by φ(q). -/
theorem characterClassAverage_single {q : ℕ} [NeZero q] (a : ℕ)
    (η : DirichletCharacter ℂ q) (v : ℂ) :
    characterClassAverage q a (fun χ => if χ=η then v else 0) = (star (η a)*v)/(q.totient : ℂ) := by
  simp only [characterClassAverage,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,div_eq_mul_inv]
  ring

/-- Uniform approximation of the twisted ψ sums by any family of models
passes to a reduced residue class with the same absolute error. -/
theorem norm_psiAP_sub_characterClassAverage_le {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (y : ℝ) (F : DirichletCharacter ℂ q → ℂ) {E : ℝ}
    (H : ∀ χ, ‖psiChar y χ-F χ‖ ≤ E) :
    ‖(psiAP y q a : ℂ)-characterClassAverage q a F‖ ≤ E := by
  rw [psiAP_eq_inv_totient_mul_sum_psiChar (NeZero.ne q) ha]
  change ‖characterClassAverage q a (psiChar y)-characterClassAverage q a F‖ ≤ E
  rw [← characterClassAverage_sub]
  exact norm_inv_totient_character_sum_le a _ H

end AnalyticNumberTheory.PrimeDistribution
