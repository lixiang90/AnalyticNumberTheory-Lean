import AnalyticNumberTheory.AnalyticTools.PeriodicThetaReflection
import AnalyticNumberTheory.DirichletLFunctions.GaussSums

/-! # Theta reflection for primitive Dirichlet characters

The positive-frequency Fourier transform of a primitive character is
its conjugate character multiplied by the Gauss sum. Substitution in
the two Gaussian reflection identities gives their classical factors.
-/

noncomputable section

open Complex AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem primitive_theta_weights (hp : χ.IsPrimitive) :
    (fun k => ZMod.dft (fun a => χ a) (-k)) =
      (fun k : ZMod q => gaussSum χ 1 * (χ⁻¹) k) := by
  funext k
  rw [dft_eq_gaussSum, neg_neg]
  exact (gaussSum_eq_inv_mul_of_isPrimitive hp k).trans (mul_comm ..)

/-- The zeroth character theta series reflects to the conjugate series with its Gauss multiplier. -/
theorem characterTheta_zero_one_div (hp : χ.IsPrimitive) {x : ℝ} (hx : 0 < x) :
    periodicTheta (fun a => χ a) 0 (1/x) =
      gaussSum χ 1 * (Real.sqrt (x/q) : ℂ) * periodicTheta (fun a => (χ⁻¹) a) 0 x := by
  rw [periodicTheta_zero_one_div _ hx, primitive_theta_weights hp, periodicTheta_const_mul]
  ring

/-- The first character theta series reflects with the extra factor −ix. -/
theorem characterTheta_one_one_div (hp : χ.IsPrimitive) {x : ℝ} (hx : 0 < x) :
    periodicTheta (fun a => χ a) 1 (1/x) =
      -I * (x : ℂ) * gaussSum χ 1 * (Real.sqrt (x/q) : ℂ) *
        periodicTheta (fun a => (χ⁻¹) a) 1 x := by
  rw [periodicTheta_one_one_div _ hx, primitive_theta_weights hp, periodicTheta_const_mul]
  ring

end AnalyticNumberTheory.DirichletLFunctions
