import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientMeans
import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicTails

/-! # Uniform upper bounds for totient averages and their logarithmic tails -/

noncomputable section

open Finset Real
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DivisorProblems

/-- Removing nonsquarefree indices can only decrease the inverse totient. -/
theorem reciprocalTotientWeight_le_inv (n : ℕ) :
    reciprocalTotientWeight n ≤ (n.totient : ℝ)⁻¹ := by
  rw [reciprocalTotientWeight_apply]
  split <;> first | rfl | positivity

/-- The exact coefficient of the mean supplies a uniform linear upper bound. -/
theorem sum_div_totient_le_mass (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ)/n.totient) ≤ reciprocalTotientMass * N := by
  have h := sum_divisor_sum_eq_weighted_floor (fun n => reciprocalTotientWeight n) N
  simp_rw [sum_reciprocalTotientWeight_divisors] at h
  rw [h]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, reciprocalTotientCoefficient d * (N : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp hd).1
      have hh : (↑(N/d) : ℝ) ≤ (N : ℝ)/d :=
        (le_div_iff₀ hp).2 (by exact_mod_cast Nat.div_mul_le_self N d)
      exact (mul_le_mul_of_nonneg_left hh (reciprocalTotientWeight_nonneg _)).trans_eq (by
        dsimp [reciprocalTotientCoefficient]; ring)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (summable_reciprocalTotientCoefficient.sum_le_tsum _
        (fun d _ => reciprocalTotientCoefficient_nonneg d)) (Nat.cast_nonneg _)

/-- The logarithmic bound for the partial inverse-totient sum holds from x = 1. -/
theorem sum_inv_totient_le_mass_log {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (n.totient : ℝ)⁻¹) ≤ reciprocalTotientMass * (1 + log x) := by
  rw [sum_inv_totient_eq_harmonic_convolution]
  have hlim (d : ℕ) : (harmonic (⌊x⌋₊/d) : ℝ) ≤ 1 + log x := by
    by_cases hd : ⌊x⌋₊/d = 0
    · simp only [hd, harmonic_zero, Rat.cast_zero]
      linarith [Real.log_nonneg hx]
    have hpos : (0 : ℝ) < (↑(⌊x⌋₊/d) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hle : (↑(⌊x⌋₊/d) : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (Nat.floor_le (zero_le_one.trans hx))
    exact (harmonic_le_one_add_log _).trans (by linarith only [Real.log_le_log hpos hle])
  have hbound (d : ℕ) : reciprocalTotientCoefficient d * (harmonic (⌊x⌋₊/d) : ℝ) ≤
      reciprocalTotientCoefficient d * (1 + log x) :=
    mul_le_mul_of_nonneg_left (hlim d) (reciprocalTotientCoefficient_nonneg _)
  have hs := summable_reciprocalTotientCoefficient.mul_right (1 + log x)
  have hnn (d : ℕ) : 0 ≤ reciprocalTotientCoefficient d * (harmonic (⌊x⌋₊/d) : ℝ) := by
    apply mul_nonneg (reciprocalTotientCoefficient_nonneg _)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  simpa only [reciprocalTotientCoefficient, tsum_mul_right, reciprocalTotientMass] using
    (Summable.of_nonneg_of_le hnn hbound hs).tsum_le_tsum hbound hs

/-- A uniform logarithmic first-moment bound on every finite tail of the normalized weights. -/
theorem reciprocalTotientCoefficient_log_tail :
    ∃ C > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ M : ℕ,
      (∑ n ∈ Ioc N M, reciprocalTotientCoefficient n * (1 + log n)) ≤ C*(1 + log N)/N := by
  let f (n : ℕ) := (n : ℝ) * reciprocalTotientWeight n * (1 + log n)
  have lognn (n : ℕ) : 0 ≤ log (n : ℝ) := by
    by_cases h : n = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
  have hF (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (reciprocalTotientWeight_nonneg _)) (by linarith [lognn n])
  have hb {N : ℕ} (hN : 1 ≤ N) :
      (∑ n ∈ Icc 1 N, f n) ≤ reciprocalTotientMass * N * (1 + log N)^1 := by
    rw [pow_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right (sum_div_totient_le_mass _) (by linarith [lognn N]))
    rw [sum_mul]
    apply sum_le_sum
    intro n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have hl := Real.log_le_log hnp (Nat.cast_le.mpr (mem_Icc.mp hn).2)
    exact mul_le_mul (by simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (reciprocalTotientWeight_le_inv n) hnp.le)
      (by linarith only [hl]) (by linarith [lognn n]) (by positivity)
  obtain ⟨C,hC,HC⟩ := logarithmic_power_tail 1 2 (by decide) hF
    (zero_lt_one.trans_le one_le_reciprocalTotientMass) hb
  refine ⟨C,hC,?_⟩
  intro N hN M
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have he (n : ℕ) (hn : n ∈ Ioc N M) : reciprocalTotientCoefficient n * (1 + log n) = f n/(n : ℝ)^2 := by
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (hN.trans (mem_Ioc.mp hn).1.le)
    dsimp only [f, reciprocalTotientCoefficient]
    field_simp
  rw [sum_congr rfl he]
  exact (HC hN M).trans_eq (by rw [pow_one]; field_simp)

end AnalyticNumberTheory.DivisorProblems
