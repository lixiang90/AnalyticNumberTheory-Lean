import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientMoments

/-! # Ordinary and logarithmic means of inverse Euler totients -/

noncomputable section

open Filter Finset Real
open scoped Topology
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DivisorProblems

/-- The coefficient of the leading logarithm in the reciprocal-totient sum. -/
def reciprocalTotientMass : ℝ := ∑' n, reciprocalTotientCoefficient n

/-- The constant term after the leading logarithm is removed. -/
def reciprocalTotientConstant : ℝ :=
  ∑' n, reciprocalTotientCoefficient n * (eulerMascheroniConstant - log n)

/-- The unit term gives a positive lower bound for the leading coefficient. -/
theorem one_le_reciprocalTotientMass : 1 ≤ reciprocalTotientMass := by
  have H := summable_reciprocalTotientCoefficient.sum_le_tsum {1}
    (fun n _ => reciprocalTotientCoefficient_nonneg n)
  simpa [reciprocalTotientMass, reciprocalTotientCoefficient, reciprocalTotientWeight_multiplicative.1] using H

/-- Subtracting the leading logarithm leaves a convergent sequence, with
constant given by the first logarithmic moment of the squarefree divisor weights. -/
theorem tendsto_sum_inv_totient_centered_nat :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (n.totient : ℝ)⁻¹) - reciprocalTotientMass * log N)
      atTop (𝓝 reciprocalTotientConstant) := by
  have H := tendsto_divisor_harmonic_centered (h := reciprocalTotientCoefficient)
    (by simp [reciprocalTotientCoefficient]) summable_reciprocalTotientCoefficient_log
  apply H.congr'
  apply Eventually.of_forall
  intro N
  have hs (d : ℕ) (hd : d ∉ Icc 1 N) :
      reciprocalTotientCoefficient d * (harmonic (N/d) : ℝ) = 0 := by
    by_cases hz : d = 0
    · simp [hz, reciprocalTotientCoefficient]
    rw [Nat.div_eq_of_lt (by simp only [mem_Icc,not_and_or,not_le] at hd; omega : N < d)]
    simp
  have hfin := (hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hs).summable
  simp_rw [mul_sub]
  rw [hfin.tsum_sub (summable_reciprocalTotientCoefficient.mul_right _), tsum_mul_right,
    sum_inv_totient_eq_harmonic_convolution]
  rfl

/-- The same constant term applies at arbitrary real cutoffs. -/
theorem tendsto_sum_inv_totient_centered :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 1 ⌊x⌋₊, (n.totient : ℝ)⁻¹) - reciprocalTotientMass * log x)
      atTop (𝓝 reciprocalTotientConstant) := by
  have H := tendsto_sum_inv_totient_centered_nat.comp (tendsto_nat_floor_atTop (α := ℝ))
  have L := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [Real.log_one] at L
  have T := H.add (L.const_mul reciprocalTotientMass)
  rw [mul_zero, add_zero] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx' : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
  change _ - reciprocalTotientMass * log ⌊x⌋₊ + reciprocalTotientMass * log ((⌊x⌋₊ : ℝ)/x) = _
  rw [Real.log_div hx'.ne' (by linarith)]
  ring

/-- The mean of n/φ(n) has the same coefficient as the logarithmic mean of 1/φ(n). -/
theorem tendsto_sum_div_totient_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (n : ℝ)/n.totient)/(N : ℝ))
      atTop (𝓝 reciprocalTotientMass) := by
  have H := tendsto_divisor_weighted_count (h := fun d => reciprocalTotientWeight d)
    (by
      simp only [abs_of_nonneg (reciprocalTotientWeight_nonneg _)]
      exact summable_reciprocalTotientCoefficient)
  apply H.congr'
  apply Eventually.of_forall
  intro N
  dsimp only
  rw [← sum_divisor_sum_eq_weighted_floor]
  simp_rw [sum_reciprocalTotientWeight_divisors]

end AnalyticNumberTheory.DivisorProblems
