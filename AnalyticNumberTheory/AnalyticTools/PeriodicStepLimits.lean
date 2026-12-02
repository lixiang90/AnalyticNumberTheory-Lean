import AnalyticNumberTheory.AnalyticTools.PeriodicStepMean
import Mathlib.Topology.Order.LeftRightLim

/-! # One-sided limits of periodic mesh functions

The floor picks the cell to the right, and the ceiling minus one picks
the cell to the left. Their average defines the symmetric value, with
the same formula at every real point.
-/

noncomputable section

open Filter Set Function
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- A mesh function is constant immediately to the right of any point and takes that right-hand value there. -/
theorem tendsto_residueStep_right (F : ZMod q → ℂ) (y : ℝ) :
    Tendsto (residueStep F) (𝓝[>] y) (𝓝 (residueStep F y)) := by
  let m := ⌊(q : ℝ)*y⌋
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hl : (m : ℝ)/q ≤ y := (div_le_iff₀ hq).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have hu : y < ((m : ℝ)+1)/q := (lt_div_iff₀ hq).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one _)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with t ht htu
  exact (residueStep_eq_on_cell F m ⟨hl.trans (show y < t from ht).le, htu⟩).symm

/-- The cell immediately to the left of y has index ⌈qy⌉−1, including when y lies on the mesh. -/
theorem tendsto_residueStep_left (F : ZMod q → ℂ) (y : ℝ) :
    Tendsto (residueStep F) (𝓝[<] y) (𝓝 (F ((⌈(q : ℝ)*y⌉-1 : ℤ) : ZMod q))) := by
  let m := ⌈(q : ℝ)*y⌉-1
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hl : (m : ℝ)/q < y := by
    apply (div_lt_iff₀ hq).mpr
    rw [mul_comm]
    dsimp only [m]
    push_cast
    linarith [Int.ceil_lt_add_one ((q : ℝ)*y)]
  have hu : y ≤ ((m : ℝ)+1)/q := by
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm]
    dsimp only [m]
    push_cast
    linarith [Int.le_ceil ((q : ℝ)*y)]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl)] with t ht htl
  exact (residueStep_eq_on_cell F m ⟨(show (m : ℝ)/q < t from htl).le, (show t < y from ht).trans_le hu⟩).symm

/-- Midpoint value of a residue mesh function, defined by its actual left and right limits. -/
def residueStepMidpoint (F : ZMod q → ℂ) (y : ℝ) : ℂ :=
  (leftLim (residueStep F) y + rightLim (residueStep F) y)/2

/-- The midpoint at y is the mean of the entries indexed by ⌈qy⌉−1 and ⌊qy⌋. -/
theorem residueStepMidpoint_eq_cells (F : ZMod q → ℂ) (y : ℝ) :
    residueStepMidpoint F y = (F ((⌈(q : ℝ)*y⌉-1 : ℤ) : ZMod q) + F (⌊(q : ℝ)*y⌋ : ZMod q))/2 := by
  rw [residueStepMidpoint, leftLim_eq_of_tendsto (tendsto_residueStep_left F y),
    rightLim_eq_of_tendsto (tendsto_residueStep_right F y)]
  rfl

end AnalyticNumberTheory.AnalyticTools
