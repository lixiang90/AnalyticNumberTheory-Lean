import AnalyticNumberTheory.DirichletLFunctions.AdditiveZetaExpansion
import AnalyticNumberTheory.DirichletLFunctions.GaussSumPrimitivity
import AnalyticNumberTheory.DirichletLFunctions.PeriodicUniqueness

/-! # Detecting primitive characters from additive zeta twists

The periodic coefficient array of the additive-zeta combination is the
full Gauss transform. Uniqueness transfers the Gauss-sum separability
criterion to a statement about functions of a complex variable.
-/

noncomputable section

open Finset Filter HurwitzZeta
open scoped ZMod

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The finite sum of periodic zeta functions weighted by a Dirichlet character. -/
def characterAdditiveZeta (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ a : ZMod q, χ a * expZeta (ZMod.toAddCircle a) s

/-- The Dirichlet coefficients of the additive-zeta combination are G(χ,n). -/
theorem characterAdditiveZeta_eq_gaussLFunction (χ : DirichletCharacter ℂ q) {s : ℂ} (h : q ≠ 1 ∨ s ≠ 1) :
    characterAdditiveZeta χ s = ZMod.LFunction (fun a => gaussSum χ a) s := by
  have hf : ZMod.dft (fun j : ZMod q => χ (-j)) = fun k => gaussSum χ k := by
    rw [ZMod.dft_comp_neg]
    funext k
    rw [dft_eq_gaussSum, neg_neg]
  rw [← hf, ZMod.LFunction_dft _ (h.imp_left fun hq => by simpa only [neg_zero] using χ.map_zero' hq)]
  exact (Equiv.sum_comp (Equiv.neg (ZMod q)) (fun a => χ a * expZeta (ZMod.toAddCircle a) s)).symm

/-- At primitive level the additive-zeta combination equals τ(χ)L(s,χ⁻¹). -/
theorem characterAdditiveZeta_of_isPrimitive {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    {s : ℂ} (h : q ≠ 1 ∨ s ≠ 1) :
    characterAdditiveZeta χ s = gaussSum χ 1 * (χ⁻¹).LFunction s := by
  rw [characterAdditiveZeta_eq_gaussLFunction χ h]
  have hG : (fun a => gaussSum χ a) = (fun a => gaussSum χ 1 * χ⁻¹ a) :=
    funext fun a => (gaussSum_eq_inv_mul_of_isPrimitive hp a).trans (mul_comm ..)
  rw [hG]
  exact periodicLFunction_const_mul (gaussSum χ 1) (fun a => χ⁻¹ a) s

/-- Agreement with the primitive twist formula along any sequence escaping to the right characterizes primitivity. -/
theorem characterAdditiveZeta_eventually_eq_iff_isPrimitive (χ : DirichletCharacter ℂ q) {s : ℕ → ℂ}
    (hs : Tendsto (fun n => (s n).re) atTop atTop) :
    (∀ᶠ n in atTop, characterAdditiveZeta χ (s n) = gaussSum χ 1 * (χ⁻¹).LFunction (s n)) ↔ χ.IsPrimitive := by
  have hr : ∀ᶠ n in atTop, s n ≠ 1 := (hs.eventually_gt_atTop 1).mono fun n ht he => by simp [he] at ht
  constructor
  · intro h
    have he : (fun a => gaussSum χ a) = (fun a => gaussSum χ 1 * χ⁻¹ a) := by
      apply periodic_coefficients_eq_of_LFunction_eq hs
      filter_upwards [h, hr] with n hn hne
      rw [← characterAdditiveZeta_eq_gaussLFunction _ (.inr hne), periodicLFunction_const_mul]
      exact hn
    apply (gaussSum_twist_iff_isPrimitive χ).mp
    intro a
    rw [star_char_apply, mul_comm]
    exact congrFun he a
  · intro hp
    exact hr.mono fun _ hn => characterAdditiveZeta_of_isPrimitive hp (.inr hn)

end AnalyticNumberTheory.DirichletLFunctions
