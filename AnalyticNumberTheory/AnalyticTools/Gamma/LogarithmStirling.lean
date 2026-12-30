import AnalyticNumberTheory.AnalyticTools.Gamma.Logarithm
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingSectorBounds

/-! # Stirling's expansion for the normalized branch of log Gamma -/

noncomputable section
open Complex Finset
open scoped Nat
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The principal terms of the logarithmic Stirling formula. -/
def logGammaMain (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * log ((2 * Real.pi : ℝ) : ℂ) + (s - 1 / 2) * log s - s

/-- Stirling's identity for the analytic logarithm normalized on the positive ray.
The equality holds in ℂ, without reducing the imaginary part modulo 2π. -/
theorem logGamma_eq_stirling {s : ℂ} (hs : s ∈ slitPlane) :
    logGamma s = logGammaMain s + stirlingRemainder s := by
  have hl : DifferentiableOn ℂ log slitPlane :=
    fun _ hz => (differentiableAt_log hz).differentiableWithinAt
  have hm : DifferentiableOn ℂ logGammaMain slitPlane :=
    ((((differentiable_id.sub_const _).differentiableOn.mul hl).const_add _).sub
      differentiable_id.differentiableOn)
  refine eqOn_slitPlane_of_eqOn_real_gt_one analyticOnNhd_logGamma
    ((hm.add differentiableOn_stirlingRemainder).analyticOnNhd isOpen_slitPlane)
    (fun x hx => ?_) hs
  have hx' := zero_lt_one.trans hx
  change logGamma x = logGammaMain x + stirlingRemainder x
  rw [logGamma_ofReal hx', real_log_gamma_eq_stirling hx', logGammaMain,
    stirlingRemainder_ofReal hx', ← ofReal_log hx'.le, ← ofReal_log (by positivity)]
  push_cast
  ring

/-- The all-order logarithmic expansion with the exact periodic Bernoulli remainder. -/
theorem logGamma_stirling_expansion (N : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    logGamma s = logGammaMain s +
      (∑ n ∈ range (N+1), (stirlingCoefficient n : ℂ)/s^(n+1)) -
        ((N+1)! : ℂ) * stirlingBernoulliIntegral (N+2) (N+2) s := by
  rw [logGamma_eq_stirling hs, stirlingRemainder_expansion N hs, add_sub_assoc]

/-- Truncation after m odd inverse powers, starting with the empty sum. -/
def logGammaApprox (m : ℕ) (s : ℂ) : ℂ :=
  logGammaMain s + ∑ j ∈ range m, (stirlingCoefficient (2*j) : ℂ)/s^(2*j+1)

/-- Odd-indexed coefficients vanish, so the first 2m slots reduce to m terms. -/
theorem logGammaApprox_eq (m : ℕ) (s : ℂ) :
    logGammaApprox m s = logGammaMain s +
      ∑ n ∈ range (2*m), (stirlingCoefficient n : ℂ)/s^(n+1) := by
  unfold logGammaApprox
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ (n := 2*m+1), sum_range_succ (n := 2*m),
      sum_range_succ, ih, stirlingCoefficient_odd]
    simp

/-- Integral form with m+1 nonzero terms and Bernoulli kernel of order 2m+2. -/
theorem logGamma_eq_approx_sub_integral (m : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    logGamma s = logGammaApprox (m+1) s -
      ((2*m+1)! : ℂ) * stirlingBernoulliIntegral (2*m+2) (2*m+2) s := by
  rw [logGamma_stirling_expansion (2*m) hs, logGammaApprox_eq, Nat.mul_succ,
    sum_range_succ (n := 2*m+1), stirlingCoefficient_odd]
  simp

/-- Explicit error bound in terms of the first omitted term and the half-angle of s. -/
theorem norm_logGamma_sub_approx_le (m : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    ‖logGamma s - logGammaApprox m s‖ ≤
      |stirlingCoefficient (2*m)| / ‖s‖^(2*m+1) * (1 + (Real.cos (s.arg/2)^(2*m+2))⁻¹) := by
  rw [logGamma_eq_stirling hs, logGammaApprox_eq, add_sub_add_left_eq_sub]
  exact norm_stirlingRemainder_sub_expansion_le m hs

end AnalyticNumberTheory.AnalyticTools.Gamma
