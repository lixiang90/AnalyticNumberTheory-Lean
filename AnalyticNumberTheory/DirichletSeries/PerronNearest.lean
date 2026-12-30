import AnalyticNumberTheory.DirichletSeries.PerronNearBand

/-! # The nearest integer and the remaining distances in Perron inversion -/

noncomputable section
open Finset
namespace AnalyticNumberTheory.DirichletSeries

variable {x T : ℝ} {n : ℕ}

/-- The nearest integer to a positive cutoff, choosing the smaller integer in a tie. -/
def perronNearest (x : ℝ) : ℕ := ⌈x - 1/2⌉₊

/-- The asymmetric endpoints encode the tie convention. -/
theorem perronNearest_bounds (hx : 1 ≤ x) :
    (perronNearest x : ℝ) - 1/2 < x ∧ x ≤ (perronNearest x : ℝ) + 1/2 := by
  unfold perronNearest
  constructor
  · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x - 1/2)]
  · linarith [Nat.le_ceil (x - 1/2)]

/-- At an integer the chosen index is the cutoff itself. -/
theorem perronNearest_nat (N : ℕ) : perronNearest N = N := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by linarith : (N:ℝ)-1/2 ≤ N)
  by_contra! h
  have h' : (perronNearest N : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold perronNearest at h'
  linarith [Nat.le_ceil ((N:ℝ) - 1/2)]

/-- At a half-integer the lower neighbour is chosen. -/
theorem perronNearest_half (N : ℕ) : perronNearest (N+1/2) = N := by
  simp [perronNearest]

/-- Every other integer is separated from the cutoff by at least one half. -/
theorem half_le_abs_sub_of_ne_perronNearest (hx : 1 ≤ x) (hn : n ≠ perronNearest x) :
    1/2 ≤ |x - (n:ℝ)| := by
  obtain ⟨hl,hu⟩ := perronNearest_bounds hx
  rcases lt_or_gt_of_ne hn with h|h
  · have h' : (n:ℝ) + 1 ≤ perronNearest x := by exact_mod_cast h
    exact (show 1/2 ≤ x-n by linarith).trans (le_abs_self _)
  · have h' : (perronNearest x:ℝ) + 1 ≤ n := by exact_mod_cast h
    exact (show 1/2 ≤ -(x-n) by linarith).trans (neg_le_abs _)

/-- A logarithmic bound for the reciprocal distances after removing only
the nearest index, even when two indices are tied. -/
theorem sum_inv_abs_sub_erase_perronNearest (hx : 2 ≤ x) :
    ∑ n ∈ (Icc 1 ⌊2*x⌋₊).erase (perronNearest x), |x - (n:ℝ)|⁻¹ ≤ 20 * Real.log x := by
  let S := Icc 1 ⌊2*x⌋₊
  let A (n : ℕ) := if 1 ≤ |x - (n:ℝ)| then |x - (n:ℝ)|⁻¹ else 0
  let B (n : ℕ) : ℝ := if |x - (n:ℝ)| < 1 then 2 else 0
  have hA (n : ℕ) : 0 ≤ A n := by unfold A; split <;> positivity
  have hB (n : ℕ) : 0 ≤ B n := by unfold B; split <;> positivity
  have hBsum : ∑ n ∈ S, B n ≤ 4 := by
    unfold B
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hcard : ((S.filter fun n : ℕ => |x - (n : ℝ)| < 1).card:ℝ) ≤ 2 := by
      exact_mod_cast card_filter_abs_sub_lt_one_le_two (by linarith : 0 ≤ x) S
    linarith
  calc
    _ ≤ ∑ n ∈ S.erase (perronNearest x), (A n+B n) := by
      apply sum_le_sum
      intro n hn
      by_cases h : 1 ≤ |x - (n:ℝ)|
      · exact (show |x - (n:ℝ)|⁻¹ = A n from (ite_eq_left h).symm).le.trans
          (le_add_of_nonneg_right (hB n))
      · have hh := half_le_abs_sub_of_ne_perronNearest (by linarith : 1 ≤ x) (mem_erase.mp hn).1
        have he : |x - (n:ℝ)|⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < |x - (n:ℝ)|)]
          linarith
        simpa only [A,B,ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add] using he
    _ ≤ ∑ n ∈ S, (A n+B n) := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun n _ _ => add_nonneg (hA n) (hB n))
    _ ≤ 12 * Real.log x + 4 := by
      rw [sum_add_distrib]
      exact add_le_add (perron_harmonic_near_band_sum hx) hBsum
    _ ≤ _ := by linarith [Real.log_le_log zero_lt_two hx,Real.log_two_gt_d9]

/-- Capped distance weight away from the jump. At the jump the weight is
zero, as its error is accounted for by the separate arctangent formula. -/
def perronDistanceWeight (x T : ℝ) (n : ℕ) : ℝ :=
  min 1 (x/(T*|x - (n:ℝ)|))

/-- Nonnegativity of the distance weights at positive height. -/
theorem perronDistanceWeight_nonneg (hx : 0 < x) (hT : 0 < T) (n : ℕ) :
    0 ≤ perronDistanceWeight x T n := by
  unfold perronDistanceWeight
  positivity

/-- No separate distance error is charged for an integer cutoff. -/
theorem perronDistanceWeight_self (T : ℝ) (N : ℕ) : perronDistanceWeight N T N = 0 := by
  simp [perronDistanceWeight]

/-- The capped weights of all indices other than the closest one have both
a counting bound and a reciprocal-height bound. -/
theorem sum_perronDistanceWeight_erase_le (hx : 2 ≤ x) (hT : 0 < T) :
    ∑ n ∈ (Icc 1 ⌊2*x⌋₊).erase (perronNearest x), perronDistanceWeight x T n ≤
      20*x*min 1 (Real.log x/T) := by
  have hx₀ : 0 < x := by linarith
  let S := (Icc 1 ⌊2*x⌋₊).erase (perronNearest x)
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min ?_ ?_
  · calc
      _ ≤ ∑ _n ∈ S, (1:ℝ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = (S.card:ℝ) := by simp
      _ ≤ ((Icc 1 ⌊2*x⌋₊).card:ℝ) := by exact_mod_cast card_le_card (erase_subset _ _)
      _ ≤ 20*x := by
        rw [Nat.card_Icc,Nat.add_sub_cancel]
        linarith [Nat.floor_le (by positivity : 0 ≤ 2*x)]
  · calc
      _ ≤ ∑ n ∈ S, (x/T)*|x-(n:ℝ)|⁻¹ := by
        refine sum_le_sum fun n _ => (min_le_right _ _).trans_eq ?_
        rw [div_mul_eq_div_div,div_eq_mul_inv (x/T)]
      _ = (x/T)*∑ n ∈ S, |x-(n:ℝ)|⁻¹ := (mul_sum ..).symm
      _ ≤ (x/T)*(20 * Real.log x) := mul_le_mul_of_nonneg_left
        (sum_inv_abs_sub_erase_perronNearest hx) (by positivity)
      _ = _ := by ring

/-- The nearest integer is a positive index in the central summation range. -/
theorem perronNearest_mem (hx : 1 ≤ x) : perronNearest x ∈ Icc 1 ⌊2*x⌋₊ := by
  obtain ⟨hl,hu⟩ := perronNearest_bounds hx
  rw [mem_Icc,Nat.le_floor_iff (by linarith : 0 ≤ 2*x)]
  refine ⟨Nat.one_le_iff_ne_zero.mpr ?_,by linarith⟩
  intro he
  rw [he,Nat.cast_zero] at hu
  linarith

/-- Below two, the distance weight of every other index is O(1/T)
without any logarithmic loss. -/
theorem perronDistanceWeight_le_of_lt_two (hx : 1 ≤ x) (h₂ : x < 2) (hT : 0 < T)
    (hn : n ≠ perronNearest x) : perronDistanceWeight x T n ≤ 4/T := by
  have hd := half_le_abs_sub_of_ne_perronNearest hx hn
  refine (min_le_right _ _).trans ?_
  rw [div_le_div_iff₀ (mul_pos hT (by linarith : 0 < |x - (n:ℝ)|)) hT]
  nlinarith [mul_le_mul_of_nonneg_left hd hT.le]

end AnalyticNumberTheory.DirichletSeries
