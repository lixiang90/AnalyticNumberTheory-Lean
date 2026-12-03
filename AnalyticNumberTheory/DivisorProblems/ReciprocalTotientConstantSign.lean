import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientPrimeConstant
import AnalyticNumberTheory.AnalyticTools.Summation.EulerMaclaurin
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The sign of the ordinary inverse-totient constant -/

open Real Finset
namespace AnalyticNumberTheory.DivisorProblems

private theorem euler_constant_lt_579 : eulerMascheroniConstant < 579/1000 := by
  have h := (abs_le.mp (AnalyticTools.Summation.abs_harmonic_sub_log_sub_gamma_sub_half_inv_le
    (N := 8) (by decide))).1
  norm_num [harmonic_succ, harmonic_zero] at h
  rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem log_lower_of_power {p k : ℕ} (h : 2^k ≤ p^64) :
    (693 : ℝ)*k/64000 ≤ log p := by
  have hr : (2 : ℝ)^k ≤ (p : ℝ)^64 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2^k) hr
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have h₂ : 0 ≤ log 2 - 693/1000 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h₂]

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 800000 in
/-- The primes through 31 already contribute more than 0.579 to the
normalized logarithmic moment. -/
theorem reciprocalTotient_prime_sum_gt :
    579/1000 < ∑' p : Nat.Primes, log p.val / ((p.val : ℝ)*(p.val-1)+1) := by
  let primes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}
  have hP : ∀ p ∈ primes, Nat.Prime p := by decide
  let e : primes ↪ Nat.Primes := ⟨fun p => ⟨p.val, hP p.val p.prop⟩,
    fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  let g (n : ℕ) := log n / ((n : ℝ)*(n-1)+1)
  have hpos (p : Nat.Primes) : 0 ≤ g p.val := by
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
    exact div_nonneg (log_nonneg hp) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp)) zero_le_one)
  have hsum := hasSum_reciprocalTotient_prime_log.summable.sum_le_tsum (Finset.univ.map e)
    (fun p _ => hpos p)
  rw [Finset.sum_map] at hsum
  change ∑ p : primes, g p ≤ _ at hsum
  rw [Finset.univ_eq_attach, Finset.sum_attach primes g] at hsum
  refine lt_of_lt_of_le ?_ hsum
  dsimp only [primes]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  dsimp only [g]
  have h2 := log_lower_of_power (p := 2) (k := 64) (by norm_num)
  have h3 := log_lower_of_power (p := 3) (k := 101) (by norm_num)
  have h5 := log_lower_of_power (p := 5) (k := 148) (by norm_num)
  have h7 := log_lower_of_power (p := 7) (k := 179) (by norm_num)
  have h11 := log_lower_of_power (p := 11) (k := 221) (by norm_num)
  have h13 := log_lower_of_power (p := 13) (k := 236) (by norm_num)
  have h17 := log_lower_of_power (p := 17) (k := 261) (by norm_num)
  have h19 := log_lower_of_power (p := 19) (k := 271) (by norm_num)
  have h23 := log_lower_of_power (p := 23) (k := 289) (by norm_num)
  have h29 := log_lower_of_power (p := 29) (k := 310) (by norm_num)
  have h31 := log_lower_of_power (p := 31) (k := 317) (by norm_num)
  norm_num only [Nat.cast_ofNat] at *
  linarith only [h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31]

/-- The constant term in the unweighted mean of the reciprocal totient is
strictly negative. -/
theorem reciprocalTotientConstant_neg : reciprocalTotientConstant < 0 := by
  rw [reciprocalTotientConstant_eq_prime_sum]
  exact mul_neg_of_pos_of_neg (zero_lt_one.trans_le one_le_reciprocalTotientMass)
    (sub_neg.mpr (euler_constant_lt_579.trans reciprocalTotient_prime_sum_gt))

end AnalyticNumberTheory.DivisorProblems
