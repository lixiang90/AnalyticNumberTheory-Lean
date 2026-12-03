import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientAsymptotic

/-! # The constant term for linear smoothing of inverse totients -/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace AnalyticNumberTheory.DivisorProblems

/-- The linearly weighted inverse-totient sum at a real endpoint. -/
def linearReciprocalTotientSum (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (1-(n : ℝ)/x)/(n.totient : ℝ)

/-- Linear smoothing subtracts the normalized mean of n/φ(n) exactly. -/
theorem linearReciprocalTotientSum_eq (x : ℝ) :
    linearReciprocalTotientSum x = (∑ n ∈ Icc 1 ⌊x⌋₊, (n.totient : ℝ)⁻¹) -
      (∑ n ∈ Icc 1 ⌊x⌋₊, (n : ℝ)/n.totient)/x := by
  rw [linearReciprocalTotientSum, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- With a linear weight, subtracting A log x leaves B−A in the limit. -/
theorem tendsto_linearReciprocalTotientSum_centered :
    Tendsto (fun x : ℝ => linearReciprocalTotientSum x - reciprocalTotientMass*log x)
      atTop (𝓝 (reciprocalTotientConstant-reciprocalTotientMass)) := by
  have hN := tendsto_sum_div_totient_div.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h := hN.mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at h
  apply (tendsto_sum_inv_totient_centered.sub h).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hp : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
  rw [linearReciprocalTotientSum_eq]
  dsimp only [Function.comp_apply]
  field_simp
  ring

/-- The additive constant for the linear weight is strictly negative. -/
theorem linearReciprocalTotient_constant_neg : reciprocalTotientConstant - reciprocalTotientMass < 0 := by
  rw [reciprocalTotientConstant_eq_mass_sub_moment]
  have hm : 0 ≤ ∑' d : ℕ, reciprocalTotientCoefficient d * log d := by
    apply tsum_nonneg
    intro d
    apply mul_nonneg (reciprocalTotientCoefficient_nonneg _)
    by_cases h : d = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
  have hA := zero_lt_one.trans_le one_le_reciprocalTotientMass
  nlinarith only [hm, hA, mul_lt_mul_of_pos_left Real.eulerMascheroniConstant_lt_two_thirds hA]

end AnalyticNumberTheory.DivisorProblems
