import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingRealBounds
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliValues

/-! # Strict Stirling bounds for the logarithm of a factorial -/

noncomputable section
open Finset Set
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The first two nonzero coefficients are 1/12 and −1/360. -/
theorem stirlingCoefficient_first_two :
    stirlingCoefficient 0 = 1/12 ∧ stirlingCoefficient 2 = -1/360 := by
  norm_num [stirlingCoefficient_eq_bernoulli, bernoulli_two, bernoulli_eq_4]

/-- The main term for log(N!) uses N+1/2 as the coefficient of log N. -/
def logFactorialMain (N : ℕ) : ℝ :=
  ((N:ℝ)+1/2)*Real.log N - N + Real.log (2*Real.pi)/2

/-- The correction to the factorial main term is precisely the real Stirling
remainder evaluated at N. -/
theorem log_factorial_sub_main {N : ℕ} (hN : 0 < N) :
    Real.log (N.factorial : ℝ) - logFactorialMain N = stirlingRemainderReal N := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', real_log_gamma_eq_stirling hx,
    logFactorialMain]
  ring

/-- At every positive real argument the first correction is an overestimate
and the leading term is an underestimate. -/
theorem stirlingRemainderReal_between {x : ℝ} (hx : 0 < x) :
    0 < stirlingRemainderReal x ∧ stirlingRemainderReal x < 1/(12*x) := by
  obtain ⟨θ,⟨hθ,hθ'⟩,he⟩ := real_logGamma_sub_approx_eq_fraction 0 hx
  rw [real_log_gamma_eq_stirling hx, realLogGammaApprox] at he
  simp only [sum_range_zero, add_zero, add_sub_cancel_left, mul_zero, zero_add,
    pow_one, stirlingCoefficient_first_two.1] at he
  rw [he]
  exact ⟨by positivity, (mul_lt_of_lt_one_left (by positivity) hθ').trans_eq (by ring)⟩

/-- The cubic correction sharpens the lower bound throughout the positive ray. -/
theorem stirlingRemainderReal_cubic_lower {x : ℝ} (hx : 0 < x) :
    1/(12*x) - 1/(360*x^3) < stirlingRemainderReal x := by
  obtain ⟨θ,hθ,he⟩ := real_logGamma_sub_approx_eq_fraction 1 hx
  rw [real_log_gamma_eq_stirling hx, realLogGammaApprox] at he
  norm_num [stirlingCoefficient_first_two.1, stirlingCoefficient_first_two.2] at he
  have h := mul_pos (sub_pos.mpr hθ.2) (show 0 < 1/(360*x^3) by positivity)
  rw [← sub_pos]
  convert h using 1
  linear_combination he

/-- Stirling's formula for log(N!) with a strict fractional error θ/(12N). -/
theorem log_factorial_eq_stirling_fraction {N : ℕ} (hN : 0 < N) :
    ∃ θ ∈ Ioo (0:ℝ) 1, Real.log (N.factorial : ℝ) = logFactorialMain N + θ/(12*N) := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨h₁,h₂⟩ := stirlingRemainderReal_between hx
  have hp : 0 < 12*(N:ℝ) := by positivity
  refine ⟨stirlingRemainderReal N * (12*N), ⟨mul_pos h₁ hp, (lt_div_iff₀ hp).mp h₂⟩, ?_⟩
  rw [mul_div_cancel_right₀ _ hp.ne', ← log_factorial_sub_main hN]
  ring

/-- Explicit lower and upper logarithmic estimates for every positive integer,
separated by exactly 1/(360N³). -/
theorem log_factorial_between {N : ℕ} (hN : 0 < N) :
    logFactorialMain N + 1/(12*N) - 1/(360*(N:ℝ)^3) < Real.log (N.factorial : ℝ) ∧
    Real.log (N.factorial : ℝ) < logFactorialMain N + 1/(12*N) := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := log_factorial_sub_main hN
  constructor
  · linarith [stirlingRemainderReal_cubic_lower hx]
  · linarith [(stirlingRemainderReal_between hx).2]

end AnalyticNumberTheory.AnalyticTools.Gamma
