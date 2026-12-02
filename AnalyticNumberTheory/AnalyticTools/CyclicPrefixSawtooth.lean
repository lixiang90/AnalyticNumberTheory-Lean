import AnalyticNumberTheory.AnalyticTools.CyclicPrefixFourier
import AnalyticNumberTheory.AnalyticTools.PeriodicStepMean
import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin

/-! # Translated sawtooth formula for cyclic cumulative sums

A zero-sum residue array defines a periodic staircase by accumulating
its entries up to and including each mesh point. Its constant term is
minus the first moment divided by the modulus. The varying part is a
finite weighted sum of translates of the centered fractional part.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools.Summation
open scoped Classical

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- Selecting the classes with representative at most j gives the ordinary inclusive prefix. -/
theorem sum_residues_val_le {A : Type*} [AddCommMonoid A] (F : ZMod q → A) {j : ℕ} (hj : j < q) :
    (∑ a : ZMod q, if a.val ≤ j then F a else 0) = ∑ n ∈ range (j+1), F n := by
  rw [sum_residues_eq_range]
  calc
    _ = ∑ n ∈ range q, if n ≤ j then F (n : ZMod q) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [ZMod.val_natCast_of_lt (mem_range.mp hn)]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      omega

private theorem staircase_sawtooth_first_period (F : ZMod q → ℂ) (hz : ∑ a, F a = 0)
    {y : ℝ} (hy : y ∈ Set.Ico 0 1) :
    residueStep (fun a => cyclicPrefix F (a+1)) y =
      -(∑ a, F a * (a.val : ℂ)) / q - ∑ a, F a * (sawtooth (y-(a.val : ℝ)/q) : ℂ) := by
  let j := ⌊(q : ℝ)*y⌋₊
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hy0 := hy.1
  have hy1 := hy.2
  have hqy : 0 ≤ (q : ℝ)*y := mul_nonneg hq.le hy0
  have hj : j < q := (Nat.floor_lt hqy).mpr (by nlinarith)
  have hl (a : ZMod q) : a.val ≤ j ↔ (a.val : ℝ)/q ≤ y := by
    rw [div_le_iff₀ hq, mul_comm y]
    exact Nat.le_floor_iff hqy
  have ht (a : ZMod q) : F a * (sawtooth (y-(a.val : ℝ)/q) : ℂ) =
      F a*((y : ℂ)+1/2) - F a*(a.val : ℂ)/q - (if a.val ≤ j then F a else 0) := by
    have hr : (0 : ℝ) ≤ (a.val : ℝ)/q := by positivity
    have hr' : (a.val : ℝ)/q < 1 := (div_lt_one hq).mpr (by exact_mod_cast a.val_lt)
    by_cases h : a.val ≤ j
    · have h0 := (hl a).mp h
      rw [sawtooth_eq_on_Ico (n := 0) (by constructor <;> simp only [Int.cast_zero, zero_add] <;> linarith), ite_eq_left h]
      push_cast
      ring
    · have h0 := lt_of_not_ge (fun H => h ((hl a).mpr H))
      rw [sawtooth_eq_on_Ico (n := -1) (by constructor <;> simp only [Int.cast_neg, Int.cast_one] <;> linarith), ite_eq_right h]
      push_cast
      ring
  have hcell : y ∈ Set.Ico ((j : ℝ)/q) (((j : ℝ)+1)/q) := by
    constructor
    · rw [div_le_iff₀ hq, mul_comm y]
      exact Nat.floor_le hqy
    · rw [lt_div_iff₀ hq, mul_comm y]
      exact Nat.lt_floor_add_one _
  have hc := residueStep_eq_on_cell (fun a => cyclicPrefix F (a+1)) (j : ℤ) (y := y)
    (by simpa only [Int.cast_natCast] using hcell)
  have hz' : ∑ n ∈ range q, F n = 0 := (sum_residues_eq_range F).symm.trans hz
  rw [hc, Int.cast_natCast, cyclicPrefix_add_one F hz', cyclicPrefix, ZMod.val_natCast_of_lt hj]
  simp_rw [ht]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hz, zero_mul, ← sum_div,
    sum_residues_val_le F hj, sum_range_succ]
  ring

/-- For zero-sum weights the inclusive cyclic staircase is its constant term minus
the weighted sum of the translated right-continuous sawtooth functions. -/
theorem residueStep_cyclicPrefix_eq_sawtooth (F : ZMod q → ℂ) (hz : ∑ a, F a = 0) (y : ℝ) :
    residueStep (fun a => cyclicPrefix F (a+1)) y =
      -(∑ a, F a * (a.val : ℂ)) / q - ∑ a, F a * (sawtooth (y-(a.val : ℝ)/q) : ℂ) := by
  have hs := staircase_sawtooth_first_period F hz ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hp := (residueStep_periodic (fun a => cyclicPrefix F (a+1))).int_mul ⌊y⌋ (Int.fract y)
  simp only [mul_one, Int.fract_add_floor] at hp
  have ht (a : ZMod q) : sawtooth (y-(a.val : ℝ)/q) = sawtooth (Int.fract y-(a.val : ℝ)/q) := by
    have h := sawtooth_periodic.int_mul ⌊y⌋ (Int.fract y-(a.val : ℝ)/q)
    rw [mul_one, sub_add_eq_add_sub, Int.fract_add_floor] at h
    exact h
  rw [hp]
  simpa only [ht] using hs

end AnalyticNumberTheory.AnalyticTools
