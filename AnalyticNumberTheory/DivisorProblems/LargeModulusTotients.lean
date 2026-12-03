import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientAsymptotic

/-! # Inverse totients on intervals of large moduli -/

noncomputable section
open Finset Real

namespace AnalyticNumberTheory.DivisorProblems

/-- Every fixed real power of log x is bounded by a constant times x on x ≥ 3. -/
theorem log_rpow_le_const_mul_self (a : ℝ) :
    ∃ K > 0, ∀ {x : ℝ}, 3 ≤ x → (log x)^a ≤ K*x := by
  let n := ⌈a⌉₊
  refine ⟨(n.factorial : ℝ), by positivity, ?_⟩
  intro x hx
  have hx₀ : 0 < x := by linarith
  have hl := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hx)
  have hh := Real.pow_div_factorial_le_exp (log x) (zero_le_one.trans hl) n
  rw [exp_log hx₀] at hh
  apply (rpow_le_rpow_of_exponent_le hl (Nat.le_ceil a)).trans
  rw [rpow_natCast]
  simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).1 hh

/-- On Q ≥ x/(log x)^b, the error (1+log x)/Q saves every logarithmic power. -/
theorem large_modulus_log_error (a b : ℝ) :
    ∃ H > 0, ∀ {x Q : ℝ}, 3 ≤ x → x/(log x)^b ≤ Q →
      (1+log x)/Q ≤ H/(log x)^a := by
  obtain ⟨K,hK,HK⟩ := log_rpow_le_const_mul_self (a+b+1)
  refine ⟨2*K, by positivity, ?_⟩
  intro x Q hx hQ
  let L := log x
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hx)
  have hL₀ := zero_lt_one.trans_le hL
  have hb := rpow_pos_of_pos hL₀ b
  have ha := rpow_pos_of_pos hL₀ a
  have hQ₀ := (div_pos hx₀ hb).trans_le hQ
  have hpow := HK hx
  change L^(a+b+1) ≤ K*x at hpow
  rw [rpow_add hL₀, rpow_add hL₀, rpow_one] at hpow
  have hxQ := (div_le_iff₀ hb).1 hQ
  change (1+L)/Q ≤ 2*K/L^a
  apply (div_le_div_iff₀ hQ₀ ha).2
  apply (le_of_mul_le_mul_right (a := L^b) _ hb)
  have hh := mul_le_mul_of_nonneg_right (show 1+L ≤ 2*L by linarith) (mul_nonneg ha.le hb.le)
  nlinarith only [hh, hpow, mul_le_mul_of_nonneg_left hxQ hK.le]

/-- The interval reciprocal-totient sum can be replaced by A log(x/Q)
with arbitrary logarithmic saving throughout the range of large moduli. -/
theorem abs_sum_inv_totient_large_interval (a b : ℝ) :
    ∃ C > 0, ∀ {x Q : ℝ}, 3 ≤ x → 1 ≤ Q → Q ≤ x → x/(log x)^b ≤ Q →
      |(∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, (q.totient : ℝ)⁻¹) -
        reciprocalTotientMass * log (x/Q)| ≤ C/(log x)^a := by
  obtain ⟨K,hK,HK⟩ := abs_sum_inv_totient_sub_log_constant
  obtain ⟨H,hH,HH⟩ := large_modulus_log_error a b
  refine ⟨2*K*H, by positivity, ?_⟩
  intro x Q hx hQ hQx hlow
  let S (u : ℝ) := ∑ q ∈ Icc 1 ⌊u⌋₊, (q.totient : ℝ)⁻¹
  let A := reciprocalTotientMass
  let B := reciprocalTotientConstant
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hQ₀ := zero_lt_one.trans_le hQ
  have hE := HH hx hlow
  have hs : S Q + (∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, (q.totient : ℝ)⁻¹) = S x := by
    simpa only [S, ← Icc_add_one_left_eq_Ioc, zero_add] using
      sum_Ioc_consecutive (fun q : ℕ => (q.totient : ℝ)⁻¹) (Nat.zero_le ⌊Q⌋₊) (Nat.floor_mono hQx)
  have hu : ∀ {v : ℝ}, 1 ≤ v → v ≤ x → Q ≤ v →
      |S v - A*log v-B| ≤ K*(H/(log x)^a) := by
    intro v hv hvx hQv
    apply (HK hv).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply (div_le_div_of_nonneg_left (by linarith [log_nonneg hv] : 0 ≤ 1+log v) hQ₀ hQv).trans
    exact (div_le_div_of_nonneg_right (by linarith only [log_le_log (zero_lt_one.trans_le hv) hvx]) hQ₀.le).trans hE
  have h₁ := hu hx₁ le_rfl hQx
  have h₂ := hu hQ hQx le_rfl
  rw [log_div hx₀.ne' hQ₀.ne']
  change |_-A*(log x-log Q)| ≤ _
  rw [show (∑ q ∈ Ioc ⌊Q⌋₊ ⌊x⌋₊, (q.totient : ℝ)⁻¹)-A*(log x-log Q) =
      (S x-A*log x-B)-(S Q-A*log Q-B) by linarith only [hs]]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end AnalyticNumberTheory.DivisorProblems
