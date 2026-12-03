import AnalyticNumberTheory.PrimeDistribution.TwistedPerronCutoffDistance
import AnalyticNumberTheory.PrimeDistribution.PrimePowerCutoffDistance

/-! # The sharp character Perron estimate at real and integral cutoffs -/

noncomputable section

open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.PrimeDistribution

/-- The sharp Perron error is uniform in the level and the character, with the
transition at the nearest distinct prime power made explicit. -/
theorem norm_twisted_perron_sub_midpoint_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x T : ℝ} (hx : 2 ≤ x) (hT : 0 < T) :
    ‖dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) x (perronCutoffAbscissa x) T -
      midpointPsiChar x χ‖ ≤ 600 * (x * (Real.log x)^2 / T +
        Real.log x * min 1 (x / (T * primePowerCutoffDistance x))) := by
  have hx₀ : 0 < x := by linarith
  exact norm_twisted_perron_sub_midpoint_le_of_primePower_gap χ hx hT (primePowerCutoffDistance_pos hx₀)
    (fun _ hp hne _ => primePowerCutoffDistance_le hx₀ hp hne)

/-- At every integral cutoff, half weight at the possible jump gives a pure
reciprocal-height bound, including when the integer itself is a prime power. -/
theorem norm_twisted_perron_sub_midpoint_nat_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T) :
    ‖dirichletContourIntegral (fun n : ℕ => χ n * (Λ n : ℂ)) N (perronCutoffAbscissa N) T -
      midpointPsiChar N χ‖ ≤ 1200 * ((N : ℝ) * (Real.log N)^2 / T) := by
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx₀ : (0 : ℝ) < N := by linarith
  have H := norm_twisted_perron_sub_midpoint_le_of_primePower_gap χ hx hT (d := N) hx₀ (by
    intro n _ hn hnear
    have hne : n ≠ N := fun h => hn (by rw [h])
    have hd := abs_lt.mp hnear
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (n : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · have hh : (N : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
      linarith)
  have hlog : (1/2 : ℝ) ≤ Real.log N :=
    (by linarith [Real.log_two_gt_d9] : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hx)
  have hlarge : 1 ≤ (N : ℝ) * Real.log N := by
    linarith [mul_le_mul hx hlog (by norm_num : (0 : ℝ) ≤ 1/2) hx₀.le]
  have hscale : (N : ℝ) / (T * N) = 1/T := by field_simp
  have hm : Real.log N * min 1 ((N : ℝ)/(T*N)) ≤ N*(Real.log N)^2/T := by
    rw [hscale]
    calc
      _ ≤ Real.log N * (1/T) := mul_le_mul_of_nonneg_left (min_le_right ..) (by linarith)
      _ ≤ (Real.log N * (1/T)) * (N * Real.log N) := le_mul_of_one_le_right (by positivity) hlarge
      _ = _ := by ring
  exact H.trans (by linarith)

end AnalyticNumberTheory.PrimeDistribution
