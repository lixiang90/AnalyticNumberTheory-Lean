import AnalyticNumberTheory.DirichletLFunctions.CharacterSums
import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola

/-! # Principal-character discrepancy at real endpoints

The principal character counts numbers coprime to its modulus. Passing
from the sharp integer-endpoint discrepancy to a real endpoint costs at
most one, because the density is at most one.
-/

noncomputable section

open Finset AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The principal character density φ(q)/q has complex norm at most one. -/
theorem norm_principal_density_le_one :
    ‖(q.totient : ℂ)/(q : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos q))).mpr (by exact_mod_cast Nat.totient_le q)

/-- At a nonnegative real endpoint the principal character sum differs from φ(q)t/q by at most 2√q+1. -/
theorem norm_partialSum_principal_sub_density_le {t : ℝ} (ht : 0 ≤ t) :
    ‖partialSum (fun m : ℕ => (1 : DirichletCharacter ℂ q) m) t -
      ((q.totient : ℂ)/q)*(t : ℂ)‖ ≤ 2*Real.sqrt q+1 := by
  let N := ⌊t⌋₊
  let P := partialSum (fun m : ℕ => (1 : DirichletCharacter ℂ q) m) t
  let D := (q.totient : ℂ)/(q : ℂ)
  have hN : ‖P-(N : ℂ)*(q.totient : ℂ)/q‖ ≤ 2*Real.sqrt q := by
    simpa only [P, N, partialSum_eq_sum_Ioc, zero_add] using norm_sum_principal_sub_le (NeZero.pos q) 0 ⌊t⌋₊
  have hgap : ‖(((N : ℝ)-t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  have hc : ‖D * (((N : ℝ)-t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) norm_principal_density_le_one).trans hgap
  change ‖P-D*(t : ℂ)‖ ≤ _
  have he : P-D*(t : ℂ) = (P-(N : ℂ)*(q.totient : ℂ)/q) + D * (((N : ℝ)-t : ℝ) : ℂ) := by
    dsimp only [D]
    push_cast
    ring
  rw [he]
  exact (norm_add_le ..).trans (add_le_add hN hc)

end AnalyticNumberTheory.DirichletLFunctions
