import AnalyticNumberTheory.DirichletSeries.PerronKernelTransition
import AnalyticNumberTheory.DirichletSeries.PerronNearBand
import AnalyticNumberTheory.DirichletSeries.SharpPerron

/-! # A finite-height Perron estimate in terms of the nearest nonzero coefficient -/

noncomputable section

open Finset

namespace AnalyticNumberTheory.DirichletSeries

private theorem sum_local_perron_errors_le {a : ℕ → ℂ} {x c T d A : ℝ}
    (hx : 2 ≤ x) (hc : 0 < c) (hT : 0 < T) (hd : 0 < d) (hA : 0 ≤ A)
    (ha : ∀ n ∈ Icc 1 ⌊2*x⌋₊, ‖a n‖ ≤ A)
    (hgap : ∀ n ∈ Icc 1 ⌊2*x⌋₊, a n ≠ 0 → (n : ℝ) ≠ x →
      |x - (n : ℝ)| < 1 → d ≤ |x - (n : ℝ)|) :
    (∑ n ∈ Icc 1 ⌊2*x⌋₊, if x/2 ≤ n ∧ (n : ℝ) ≠ x then
      ‖a n‖ * ‖perronKernel (x/n) c T - (perronLimit (x/n) : ℂ)‖ else 0) ≤
      (A * (3 * (2 : ℝ)^c) * (x/T)) * (12 * Real.log x) +
        2 * (A * (3 * (2 : ℝ)^c) * min 1 (x/(T*d))) := by
  let S := Icc 1 ⌊2*x⌋₊
  let K := A * (3 * (2 : ℝ)^c)
  let w := min 1 (x/(T*d))
  have hx₀ : 0 < x := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hw : 0 ≤ w := le_min zero_le_one (by positivity)
  let F (n : ℕ) := (K * (x/T)) * (if 1 ≤ |x - (n : ℝ)| then |x - (n : ℝ)|⁻¹ else 0)
  let G (n : ℕ) := if |x - (n : ℝ)| < 1 then K*w else 0
  have hF (n : ℕ) : 0 ≤ F n := by dsimp [F]; split_ifs <;> positivity
  have hG (n : ℕ) : 0 ≤ G n := by dsimp [G]; split_ifs <;> positivity
  have hpoint (n : ℕ) (hn : n ∈ S) :
      (if x/2 ≤ n ∧ (n : ℝ) ≠ x then
        ‖a n‖ * ‖perronKernel (x/n) c T - (perronLimit (x/n) : ℂ)‖ else 0) ≤ F n + G n := by
    split_ifs with h
    · by_cases hz : a n = 0
      · simpa [hz] using add_nonneg (hF n) (hG n)
      have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      have hn₂ : (n : ℝ) ≤ 2*x := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2
      by_cases hnear : |x - (n : ℝ)| < 1
      · have hk := norm_perronKernel_div_sub_limit_le hx₀ hn₀ h.1 hn₂ hd (hgap n hn hz h.2 hnear) hc hT
        simp only [F, G, ite_eq_right hnear.not_ge, ite_eq_left hnear, mul_zero, zero_add]
        exact (mul_le_mul (ha n hn) hk (norm_nonneg _) hA).trans_eq (by dsimp [w, K]; ring)
      · have hfar := le_of_not_gt hnear
        have hdist : 0 < |x - (n : ℝ)| := zero_lt_one.trans_le hfar
        have hk := (norm_perronKernel_div_sub_limit_le hx₀ hn₀ h.1 hn₂ hdist le_rfl hc hT).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
        simp only [F, G, ite_eq_left hfar, ite_eq_right hnear, add_zero]
        exact (mul_le_mul (ha n hn) hk (norm_nonneg _) hA).trans_eq (by dsimp [K]; ring)
    · exact add_nonneg (hF n) (hG n)
  have hFsum : ∑ n ∈ S, F n ≤ (K * (x/T)) * (12 * Real.log x) := by
    simp only [F, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (perron_harmonic_near_band_sum hx) (by positivity)
  have hGsum : ∑ n ∈ S, G n ≤ 2 * (K*w) := by
    change (∑ n ∈ S, if |x - (n : ℝ)| < 1 then K*w else 0) ≤ _
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK hw)
    exact_mod_cast card_filter_abs_sub_lt_one_le_two hx₀.le S
  exact (sum_le_sum hpoint).trans ((sum_add_distrib ..).le.trans (add_le_add hFsum hGsum))

private theorem sum_perron_jump_le {a : ℕ → ℂ} {x c T A : ℝ} (hc : 0 < c)
    (hT : 0 < T) (hA : 0 ≤ A) (ha : ∀ n ∈ Icc 1 ⌊2*x⌋₊, ‖a n‖ ≤ A) :
    (∑ n ∈ Icc 1 ⌊2*x⌋₊, if (n : ℝ) = x then ‖a n‖ * (c/(Real.pi*T)) else 0) ≤
      A * (c/(Real.pi*T)) := by
  let S := Icc 1 ⌊2*x⌋₊
  calc
    _ ≤ ∑ n ∈ S, if n = ⌊x⌋₊ then A * (c/(Real.pi*T)) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases he : (n : ℝ) = x
      · have hn' : n = ⌊x⌋₊ := by rw [← he, Nat.floor_natCast]
        simp only [ite_eq_left he, ite_eq_left hn']
        exact mul_le_mul_of_nonneg_right (ha n hn) (by positivity)
      · simp only [ite_eq_right he]
        split_ifs <;> positivity
    _ ≤ _ := by rw [sum_ite_eq']; split_ifs <;> first | rfl | positivity

/-- Finite-height midpoint Perron inversion with a distance parameter. Only nonzero
coefficients strictly within distance one of x and different from x constrain d.
The exact jump has its own reciprocal-height error. -/
theorem perron_midpoint_error_le_of_gap {a : ℕ → ℂ} {x c T d A : ℝ}
    (hx : 2 ≤ x) (hc : 0 < c) (hT : 0 < T) (hd : 0 < d) (hA : 0 ≤ A)
    (hs : LSeriesSummable a (c : ℂ)) (ha : ∀ n ∈ Icc 1 ⌊2*x⌋₊, ‖a n‖ ≤ A)
    (hgap : ∀ n ∈ Icc 1 ⌊2*x⌋₊, a n ≠ 0 → (n : ℝ) ≠ x →
      |x - (n : ℝ)| < 1 → d ≤ |x - (n : ℝ)|) :
    ‖dirichletContourIntegral a x c T - midpointPartialSum a x‖ ≤
      (x^c / (Real.pi*T*Real.log 2)) * ∑' n, ‖LSeries.term a (c : ℂ) n‖ +
      (A * (3 * (2 : ℝ)^c) * (x/T)) * (12 * Real.log x) +
      2 * (A * (3 * (2 : ℝ)^c) * min 1 (x/(T*d))) + A * (c/(Real.pi*T)) := by
  have H := perron_midpoint_error_le_local_kernel (by linarith : 0 < x) hc hT hs
  exact H.trans ((add_le_add (add_le_add le_rfl (sum_local_perron_errors_le hx hc hT hd hA ha hgap))
    (sum_perron_jump_le hc hT hA ha)).trans_eq (by ring))

end AnalyticNumberTheory.DirichletSeries
