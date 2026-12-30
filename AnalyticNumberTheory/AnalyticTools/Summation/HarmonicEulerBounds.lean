import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerSign
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliPolynomials

/-! # Enclosing the harmonic numbers between consecutive truncations -/

noncomputable section
open Finset
open scoped Nat
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Increasing the order by one includes one more even correction. -/
theorem harmonicEulerCorrection_succ {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    harmonicEulerCorrection (m+1) x = harmonicEulerCorrection m x -
      bernoulliKernel (2*m) 0 * (2*m-1)! / x^(2*m) := by
  rw [harmonicEulerCorrection, sum_Ico_succ_top hm, harmonicEulerCorrection, sub_add_eq_sub_sub]

/-- The normalized error is strictly between zero and the magnitude of
the first omitted term, at every positive order and every positive cutoff. -/
theorem harmonic_euler_remainder_bounds {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    0 < (-1:ℝ)^m * ((harmonic N:ℝ) - Real.log N - Real.eulerMascheroniConstant -
      harmonicEulerCorrection m N) ∧
    (-1:ℝ)^m * ((harmonic N:ℝ) - Real.log N - Real.eulerMascheroniConstant -
      harmonicEulerCorrection m N) <
      |bernoulliKernel (2*m) 0| * (2*m-1)! / (N:ℝ)^(2*m) := by
  refine ⟨harmonic_euler_remainder_sign hN hm, ?_⟩
  have hn := harmonic_euler_remainder_sign hN (Nat.succ_pos m)
  rw [harmonicEulerCorrection_succ hm] at hn
  have he := abs_of_pos (bernoulliKernel_even_sign hm)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at he
  rw [he]
  rw [pow_succ] at hn ⊢
  apply sub_pos.mp
  convert hn using 1
  ring

/-- The absolute error in the finite approximation to Euler's constant
is strictly smaller than the first omitted even correction. -/
theorem abs_eulerMascheroniConstant_sub_harmonic_approx_lt {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) :
    |Real.eulerMascheroniConstant -
      ((harmonic N:ℝ) - Real.log N - harmonicEulerCorrection m N)| <
      |bernoulliKernel (2*m) 0| * (2*m-1)! / (N:ℝ)^(2*m) := by
  obtain ⟨hpos,hlt⟩ := harmonic_euler_remainder_bounds hN hm
  rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hlt
  rw [abs_sub_comm, sub_right_comm]
  exact hlt

/-- The truncations through the square and fourth powers give strict
lower and upper bounds, respectively, for H_N. -/
theorem harmonic_between_quadratic_and_quartic {N : ℕ} (hN : 1 ≤ N) :
    Real.log N + Real.eulerMascheroniConstant + 1/(2*(N:ℝ)) - 1/(12*(N:ℝ)^2) <
      (harmonic N:ℝ) ∧
    (harmonic N:ℝ) < Real.log N + Real.eulerMascheroniConstant + 1/(2*(N:ℝ)) -
      1/(12*(N:ℝ)^2) + 1/(120*(N:ℝ)^4) := by
  have h₂ := harmonic_euler_remainder_sign hN (by decide : 1 ≤ 2)
  have h₃ := harmonic_euler_remainder_sign hN (by decide : 1 ≤ 3)
  have h₁ : harmonicEulerCorrection 1 N = 1/(2*(N:ℝ)) := by simp [harmonicEulerCorrection]
  have h₂' : harmonicEulerCorrection 2 N = 1/(2*(N:ℝ)) - 1/(12*(N:ℝ)^2) := by
    rw [harmonicEulerCorrection_succ (le_refl 1), h₁]
    norm_num [bernoulliKernel_two]
    ring
  have h₃' : harmonicEulerCorrection 3 N = harmonicEulerCorrection 2 N + 1/(120*(N:ℝ)^4) := by
    rw [harmonicEulerCorrection_succ (by decide : 1 ≤ 2)]
    norm_num [bernoulliKernel_four]
    ring
  rw [h₃', h₂'] at h₃
  rw [h₂'] at h₂
  constructor <;> linarith only [h₂,h₃]

end AnalyticNumberTheory.AnalyticTools.Summation
