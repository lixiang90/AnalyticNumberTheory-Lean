import AnalyticNumberTheory.PrimeDistribution.ThetaProgressionVariance
import AnalyticNumberTheory.PrimeDistribution.BarbanDavenportHalberstam

/-! # Removing prime powers from the Barban–Davenport–Halberstam bound -/

noncomputable section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
namespace AnalyticNumberTheory.PrimeDistribution

/-- Summation over the full residue system recovers exactly the weight of
the prime powers of exponent at least two. -/
theorem sum_psiAP_sub_thetaAP_all (x : ℝ) {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ range q, (psiAP x q a - thetaAP x q a) = Chebyshev.psi x - Chebyshev.theta x := by
  have fibers (S : Finset ℕ) (w : ℕ → ℝ) :
      (∑ a ∈ range q, ∑ n ∈ S with n ≡ a [MOD q], w n) = ∑ n ∈ S, w n := by
    conv_rhs => rw [← sum_fiberwise_of_maps_to (g := fun n : ℕ => n%q) (t := range q)
      (fun n (_ : n ∈ S) => mem_range.mpr (Nat.mod_lt n hq))]
    apply sum_congr rfl
    intro a ha
    simp only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha)]
  have θ (a : ℕ) : thetaAP x q a = ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime with n ≡ a [MOD q], log n := by
    simp only [thetaAP, filter_filter]
  rw [sum_sub_distrib]
  simp_rw [psiAP, θ, fibers]
  simp only [Chebyshev.psi, Chebyshev.theta, ← Icc_add_one_left_eq_Ioc, zero_add]

/-- The cost of deleting higher prime powers in the mean square is O(x) per
modulus, uniformly in q. -/
theorem thetaProgressionVariance_le_psi_mean {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    thetaProgressionVariance x q ≤
      2*(∑ a ∈ (range q).filter (fun a => a.Coprime q), (psiAP x q a-x/q.totient)^2) +
      2*((log 4+4)*3)^2*x := by
  let R := (range q).filter (fun a => a.Coprime q)
  let d (a : ℕ) := psiAP x q a - thetaAP x q a
  have hd (a : ℕ) : 0 ≤ d a := sub_nonneg.mpr (thetaAP_le_psiAP x q a)
  have hsum : (∑ a ∈ R, d a) ≤ (log 4+4)*3*sqrt x := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hd a)).trans
    change (∑ a ∈ range q, (psiAP x q a-thetaAP x q a)) ≤ _
    rw [sum_psiAP_sub_thetaAP_all x hq]
    exact (le_abs_self _).trans (abs_psi_sub_theta_le_mul_sqrt x)
  have he := (sum_sq_le_sq_sum_of_nonneg (s := R) (fun a _ => hd a)).trans
    (pow_le_pow_left₀ (sum_nonneg (fun a _ => hd a)) hsum 2)
  rw [mul_pow, Real.sq_sqrt hx] at he
  change (∑ a ∈ R, _) ≤ _
  calc
    _ ≤ ∑ a ∈ R, (2*(psiAP x q a-x/q.totient)^2 + 2*(d a)^2) := by
      apply sum_le_sum
      intro a _
      have h := sq_nonneg (psiAP x q a-x/q.totient+d a)
      dsimp only [d] at h ⊢
      nlinarith only [h]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [he]

/-- Barban–Davenport–Halberstam for the prime-weighted function θ,
including every real modulus endpoint in the logarithmic range. -/
theorem barban_davenport_halberstam_theta {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∀ {x Q : ℝ}, 3 ≤ x → x/(log x)^B ≤ Q → Q ≤ x →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, thetaProgressionVariance x q) ≤ C*x*Q*log x := by
  obtain ⟨C,hC,HC⟩ := barban_davenport_halberstam B hB
  let P := ((log 4+4)*3)^2
  have hP : 0 ≤ P := sq_nonneg _
  refine ⟨2*C+2*P, by positivity, ?_⟩
  intro x Q hx hQ hQx
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ log x := (Real.le_log_iff_exp_le hx₀).2 (Real.exp_one_lt_three.le.trans hx)
  have hQ₀ := (div_pos hx₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) B)).trans_le hQ
  have hh := HC (by linarith : 2 ≤ x) hQ hQx
  have hdiff := sum_le_sum (s := Icc 1 ⌊Q⌋₊) (fun q hq => thetaProgressionVariance_le_psi_mean hx₀.le (mem_Icc.mp hq).1)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel_right] at hdiff
  have he := mul_le_mul_of_nonneg_right (Nat.floor_le hQ₀.le) (mul_nonneg (by positivity : 0 ≤ 2*P) hx₀.le)
  have hl := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hP hx₀.le) hQ₀.le) hL
  apply hdiff.trans
  change 2*_ + (⌊Q⌋₊ : ℝ)*(2*P*x) ≤ (2*C+2*P)*x*Q*log x
  nlinarith only [hh, he, hl]

end AnalyticNumberTheory.PrimeDistribution
