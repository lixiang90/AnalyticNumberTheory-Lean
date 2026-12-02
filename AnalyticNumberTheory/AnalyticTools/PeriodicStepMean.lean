import AnalyticNumberTheory.AnalyticTools.ResidueSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Mean of a periodic step function on residue classes

Extend an array of q complex weights to a periodic step function of
period one. Its integral equals the arithmetic average of its values,
with intervals closed on the left.
-/

noncomputable section

open Finset MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ}

/-- The periodic step function taking weight F(n) on [n/q,(n+1)/q). -/
def residueStep (F : ZMod q → ℂ) (y : ℝ) : ℂ :=
  F (⌊(q : ℝ)*y⌋ : ZMod q)

/-- The extension of a residue array by steps of length 1/q is one-periodic. -/
theorem residueStep_periodic (F : ZMod q → ℂ) : Function.Periodic (residueStep F) 1 := by
  intro y
  simp [residueStep, mul_add, Int.floor_add_natCast]

variable [NeZero q]

/-- On each half-open cell the step function is equal to its prescribed value. -/
theorem residueStep_eq_on_cell (F : ZMod q → ℂ) (n : ℤ) {y : ℝ}
    (hy : y ∈ Set.Ico ((n : ℝ)/q) (((n : ℝ)+1)/q)) : residueStep F y = F (n : ZMod q) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have he : ⌊(q : ℝ)*y⌋ = n := by
    rw [Int.floor_eq_iff, mul_comm]
    exact ⟨(div_le_iff₀ hq).mp hy.1, (lt_div_iff₀ hq).mp hy.2⟩
  simp [residueStep, he]

/-- Integration against a continuous weight reduces to the integrals of that weight on the mesh cells. -/
theorem integral_residueStep_mul (F : ZMod q → ℂ) {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ y in (0 : ℝ)..1, residueStep F y * g y) =
      ∑ n ∈ range q, F (n : ZMod q) * ∫ y in (n : ℝ)/q..((n : ℝ)+1)/q, g y := by
  let grid (n : ℕ) := (n : ℝ)/(q : ℝ)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hmono (n : ℕ) : grid n ≤ grid (n+1) := by dsimp only [grid]; gcongr; omega
  have he (n : ℕ) : Set.EqOn (fun y => residueStep F y * g y) (fun y => F (n : ZMod q) * g y)
      (Set.uIoo (grid n) (grid (n+1))) := by
    intro y hy
    rw [Set.uIoo_of_le (hmono n)] at hy
    have hs := residueStep_eq_on_cell F (n : ℤ) (y := y)
      (by simpa [grid] using (show grid n ≤ y ∧ y < grid (n+1) from ⟨hy.1.le, hy.2⟩))
    simpa only [Int.cast_natCast] using congrArg (fun z : ℂ => z*g y) hs
  have hint (n : ℕ) : IntervalIntegrable (fun y => residueStep F y * g y) volume (grid n) (grid (n+1)) :=
    (intervalIntegrable_congr_uIoo (he n)).mpr ((hg.const_mul _).intervalIntegrable ..)
  have hcell (n : ℕ) : (∫ y in grid n..grid (n+1), residueStep F y * g y) =
      F (n : ZMod q) * ∫ y in grid n..grid (n+1), g y := by
    rw [intervalIntegral.integral_congr_uIoo (he n), intervalIntegral.integral_const_mul]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := grid) (n := q) (fun k _ => hint k)
  have hg₀ : grid 0 = 0 := by simp [grid]
  have hgq : grid q = 1 := div_self hq.ne'
  rw [hg₀, hgq] at hs
  rw [← hs]
  simpa only [grid, Nat.cast_add, Nat.cast_one] using sum_congr (s₁ := range q) rfl (fun n _ => hcell n)

/-- Integrating over a full period takes the arithmetic mean of the q residue weights. -/
theorem integral_residueStep (F : ZMod q → ℂ) :
    (∫ y in (0 : ℝ)..1, residueStep F y) = (q : ℂ)⁻¹ * ∑ a : ZMod q, F a := by
  have hh := integral_residueStep_mul F (g := fun _ => (1 : ℂ)) continuous_const
  simp only [mul_one, intervalIntegral.integral_const, Complex.real_smul] at hh
  rw [hh, sum_residues_eq_range, mul_sum]
  apply sum_congr rfl
  intro n _
  have hlen : ((n : ℝ)+1)/q - (n : ℝ)/q = 1/(q : ℝ) := by ring
  rw [hlen]
  push_cast
  ring

end AnalyticNumberTheory.AnalyticTools
