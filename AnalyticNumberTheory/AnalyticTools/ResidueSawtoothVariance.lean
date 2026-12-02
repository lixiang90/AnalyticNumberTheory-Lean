import AnalyticNumberTheory.AnalyticTools.ResidueSawtooth
import AnalyticNumberTheory.AnalyticTools.ResidueSummation

/-! # Exact variance of the centered residue sawtooth

The equally spaced representatives have mean (q−1)/2 and variance
(q²−1)/12 before normalization by q. This finite computation gives
the exact squared energy of the zero-mean sawtooth array.
-/

noncomputable section

open Finset

namespace AnalyticNumberTheory.AnalyticTools

private theorem range_power_moments (R : Type*) [Field R] [CharZero R] (q : ℕ) :
    (∑ n ∈ range q, (n : R)) = (q : R)*(q-1 : R)/2 ∧
      (∑ n ∈ range q, (n : R)^2) = (q : R)*(q-1 : R)*(2*q-1 : R)/6 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    simp only [sum_range_succ, ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

variable {q : ℕ} [NeZero q]

/-- The centered sawtooth sampled on the residue mesh, with exact average zero. -/
def centeredResidueSawtooth (a : ZMod q) : ℂ :=
  ((a.val : ℂ)-((q : ℂ)-1)/2)/q

/-- Centering the sampled right-continuous sawtooth shifts it up by 1/(2q). -/
theorem centeredResidueSawtooth_eq_add_const (a : ZMod q) :
    centeredResidueSawtooth a = residueSawtooth a + 1/(2*(q : ℂ)) := by
  rw [centeredResidueSawtooth, residueSawtooth]
  field_simp [(show (q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne q))]
  ring

/-- The values of the centered sampled sawtooth sum to zero. -/
theorem sum_centeredResidueSawtooth :
    (∑ a : ZMod q, centeredResidueSawtooth a) = 0 := by
  rw [sum_residues_eq_range]
  calc
    _ = ∑ n ∈ range q, ((n : ℂ)-((q : ℂ)-1)/2)/(q : ℂ) := by
      exact sum_congr rfl fun n hn => by rw [centeredResidueSawtooth, ZMod.val_natCast_of_lt (mem_range.mp hn)]
    _ = _ := by
      rw [← sum_div, sum_sub_distrib, (range_power_moments ℂ q).1]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring

/-- The squared norm summed over the centered mesh is (q²−1)/(12q), including the degenerate level q=1. -/
theorem sum_sq_norm_centeredResidueSawtooth :
    (∑ a : ZMod q, ‖centeredResidueSawtooth a‖^2) = ((q : ℝ)^2-1)/(12*q) := by
  let c := ((q : ℝ)-1)/2
  rw [sum_residues_eq_range]
  calc
    _ = ∑ n ∈ range q, ((n : ℝ)^2-2*c*(n : ℝ)+c^2)/(q : ℝ)^2 := by
      refine sum_congr rfl fun n hn => ?_
      have h : centeredResidueSawtooth (n : ZMod q) = ((((n : ℝ)-c)/q : ℝ) : ℂ) := by
        rw [centeredResidueSawtooth, ZMod.val_natCast_of_lt (mem_range.mp hn)]
        dsimp only [c]
        push_cast
        rfl
      rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      ring
    _ = _ := by
      rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, (range_power_moments ℝ q).1,
        (range_power_moments ℝ q).2]
      simp only [sum_const, card_range, nsmul_eq_mul, c]
      field_simp [(show (q : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne q))]
      ring

end AnalyticNumberTheory.AnalyticTools
