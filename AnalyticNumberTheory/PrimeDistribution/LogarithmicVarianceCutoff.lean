import AnalyticNumberTheory.DivisorProblems.LargeModulusTotients

/-! # Choosing a logarithmic modulus cutoff for variance estimates -/

noncomputable section
open Real AnalyticNumberTheory.DivisorProblems

namespace AnalyticNumberTheory.PrimeDistribution

/-- For any target saving, a cutoff in the logarithmic range makes xQ log x
small enough. Taking the maximum with one covers all real x ≥ 3. -/
theorem exists_logarithmic_variance_cutoff (a : ℝ) :
    ∃ b > (0 : ℝ), ∃ K > 0, ∀ {x : ℝ}, 3 ≤ x → ∃ Q : ℝ,
      1 ≤ Q ∧ Q ≤ x ∧ x/(log x)^b ≤ Q ∧ x*Q*log x ≤ K*(x^2/(log x)^a) := by
  obtain ⟨H,hH,HH⟩ := log_rpow_le_const_mul_self (a+1)
  let b := max a 0 + 2
  have hb : 0 < b := by dsimp only [b]; linarith only [le_max_right a 0]
  have hab : a+1 ≤ b := by dsimp only [b]; linarith only [le_max_left a 0]
  let K := max 1 H
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨b,hb,K,zero_lt_one.trans_le hK,?_⟩
  intro x hx
  let L := log x
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hx)
  have hL₀ := zero_lt_one.trans_le hL
  have ha := rpow_pos_of_pos hL₀ a
  have hbp := rpow_pos_of_pos hL₀ b
  let Q := max 1 (x/L^b)
  refine ⟨Q,le_max_left ..,max_le (by linarith) (div_le_self hx₀.le (one_le_rpow hL hb.le)),le_max_right ..,?_⟩
  have hq : Q*L^(a+1) ≤ K*x := by
    rcases max_cases 1 (x/L^b) with ⟨he,_⟩ | ⟨he,_⟩
    · dsimp only [Q]
      rw [he,one_mul]
      exact (HH hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hx₀.le)
    · dsimp only [Q]
      rw [he]
      calc
        _ ≤ x/L^b*L^b := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL hab) (div_nonneg hx₀.le hbp.le)
        _ = x := div_mul_cancel₀ _ hbp.ne'
        _ ≤ K*x := le_mul_of_one_le_left hx₀.le hK
  rw [rpow_add hL₀, rpow_one] at hq
  change x*Q*L ≤ K*(x^2/L^a)
  rw [← mul_div_assoc, le_div_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_left hq hx₀.le]

/-- The power error in the interval asymptotic is at most Qx for 0 < Q ≤ x. -/
theorem hooley_power_error_le {x Q : ℝ} (hQ : 0 < Q) (hQx : Q ≤ x) :
    Q^(5/4 : ℝ)*x^(3/4 : ℝ) ≤ Q*x := by
  have hx := hQ.trans_le hQx
  rw [show (5/4 : ℝ) = 1+1/4 by norm_num, rpow_add hQ, rpow_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hQ.le
  calc
    _ ≤ x^(1/4 : ℝ)*x^(3/4 : ℝ) := mul_le_mul_of_nonneg_right
      (rpow_le_rpow hQ.le hQx (by norm_num)) (rpow_nonneg hx.le _)
    _ = x := by rw [← rpow_add hx]; norm_num

/-- The two candidate main terms up to Q are bounded by a constant times
xQ log x whenever 1 ≤ Q ≤ x and x ≥ 3. -/
theorem abs_modulus_variance_main_le (c : ℝ) {x Q : ℝ} (hx : 3 ≤ x) (hQ : 1 ≤ Q) (hQx : Q ≤ x) :
    |Q*x*log Q+c*Q*x| ≤ (1+|c|)*(x*Q*log x) := by
  have hx₀ : 0 < x := by linarith
  have hQ₀ := zero_lt_one.trans_le hQ
  have hL := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hx)
  have hl : |log Q+c| ≤ (1+|c|)*log x := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (log_nonneg hQ)]
    linarith only [log_le_log hQ₀ hQx, le_mul_of_one_le_right (abs_nonneg c) hL]
  rw [show Q*x*log Q+c*Q*x = (Q*x)*(log Q+c) by ring, abs_mul, abs_of_pos (mul_pos hQ₀ hx₀)]
  exact (mul_le_mul_of_nonneg_left hl (mul_nonneg hQ₀.le hx₀.le)).trans_eq (by ring)

end AnalyticNumberTheory.PrimeDistribution
