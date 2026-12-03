import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.DiskLogInterpolation
import AnalyticNumberTheory.RiemannZeta.EulerLogBounds
import AnalyticNumberTheory.RiemannZeta.ReflectedGrowth

/-! # A sublogarithmic branch of log zeta on a zero-free disk -/

noncomputable section

open Complex Real Set Metric Filter
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.RiemannZeta

/-- The three-circles exponent for the radii 1, 4 and 5. -/
def zetaDiskLogExponent : ℝ := Real.log 4 / Real.log 5

/-- The logarithmic interpolation exponent is strictly between zero and one. -/
theorem zetaDiskLogExponent_mem_Ioo : zetaDiskLogExponent ∈ Ioo (0 : ℝ) 1 := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  exact ⟨div_pos (Real.log_pos (by norm_num)) h5, (div_lt_one h5).mpr (Real.log_lt_log (by norm_num) (by norm_num))⟩

private theorem disk_coordinates {z : ℂ} {T r : ℝ} (hz : z ∈ ball (3 + (T : ℂ) * I) r) :
    3 - r < z.re ∧ T - r < z.im ∧ z.im < T + r := by
  rw [mem_ball, dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans_lt hz
  have hy := (Complex.abs_im_le_norm _).trans_lt hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re] at hx hy
  norm_num at hx hy
  exact ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩

private theorem disk_log_modulus_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ}, 8 ≤ T → 1 ≤ Real.log T →
      ∀ z ∈ ball (3 + (T : ℂ) * I) 6, riemannZeta z ≠ 0 →
        Real.log ‖riemannZeta z / riemannZeta (3 + (T : ℂ) * I)‖ ≤ A * Real.log T := by
  obtain ⟨C, hC, H⟩ := norm_riemannZeta_half_plane_polynomial (l := -3) (by norm_num)
  let K := 2 * C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨|Real.log K| + 9, by positivity, fun {T} hT hlog z hz hn => ?_⟩
  have ht : 0 < T := by linarith
  obtain ⟨hx, hy, hy'⟩ := disk_coordinates hz
  have hi : 2 ≤ |z.im| := by rw [abs_of_pos (by linarith)]; linarith
  have hb := H (s := z) (by linarith) hi
  have hc : riemannZeta (3 + (T : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hi₀ : ‖riemannZeta (3 + (T : ℂ) * I)‖⁻¹ ≤ 2 := by
    have h := inv_norm_riemannZeta_le_of_one_lt_re (by norm_num : (1 : ℝ) < 3) T
    norm_num at h ⊢
    linarith
  let X := |z.im| + 2
  have hX : 0 < X := by dsimp [X]; positivity
  have hXT : X ≤ T ^ 2 := by
    dsimp [X]
    rw [abs_of_pos (by linarith)]
    nlinarith only [hy', hT, mul_nonneg (show 0 ≤ T - 8 by linarith) (show 0 ≤ T + 7 by linarith)]
  have hnorm : ‖riemannZeta z / riemannZeta (3 + (T : ℂ) * I)‖ ≤ K * X ^ (9 / 2 : ℝ) := by
    rw [norm_div, div_eq_mul_inv]
    convert mul_le_mul hb hi₀ (inv_nonneg.mpr (norm_nonneg _)) (by positivity) using 1 <;> dsimp [K, X] <;> norm_num <;> ring
  have hlogX := Real.log_le_log hX hXT
  rw [Real.log_pow] at hlogX
  norm_num at hlogX
  calc
    _ ≤ Real.log (K * X ^ (9 / 2 : ℝ)) := Real.log_le_log (norm_pos_iff.mpr (div_ne_zero hn hc)) hnorm
    _ = Real.log K + 9 / 2 * Real.log X := by rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX _).ne', Real.log_rpow hX]
    _ ≤ _ := by nlinarith only [hlogX, le_abs_self (Real.log K), le_mul_of_one_le_right (abs_nonneg (Real.log K)) hlog]

/-- In a zero-free disk of radius six about 3+iT, the Euler logarithm
at the center extends to a holomorphic logarithm. It is O(log T) on the
closed disk of radius five and O((log T)^(log 4/log 5)) on radius four. -/
theorem exists_log_riemannZeta_on_zero_free_disk :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let z₀ := 3 + (T : ℂ) * I
      (∀ z ∈ ball z₀ 6, riemannZeta z ≠ 0) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ 6) ∧ g z₀ = logZeta z₀ ∧
        (∀ z ∈ ball z₀ 6, Complex.exp (g z) = riemannZeta z) ∧
        (∀ z ∈ ball z₀ 6, deriv g z = logDeriv riemannZeta z) ∧
        (∀ z ∈ closedBall z₀ 5, ‖g z‖ ≤ C * Real.log T) ∧
        (∀ z ∈ closedBall z₀ 4, ‖g z‖ ≤ C * (Real.log T) ^ zetaDiskLogExponent) := by
  obtain ⟨A, hA, HA⟩ := disk_log_modulus_bound
  let M := 4 * Real.log 6
  let B := 10 * A
  let β := zetaDiskLogExponent
  have hβ : 0 < β := zetaDiskLogExponent_mem_Ioo.1
  have hM : 0 < M := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hB : 0 < B := by dsimp [B]; positivity
  let D := M ^ (1 - β) * B ^ β
  have hD : 0 < D := by dsimp [D]; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max B D + Real.log 2, by linarith [le_max_left B D], ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  intro z₀ hn
  have hL₀ : 0 < Real.log T := by linarith
  have center : 1 < z₀.re := by simp [z₀]
  have hcenter := riemannZeta_ne_zero_of_one_lt_re center
  have hz : ‖logZeta z₀‖ ≤ Real.log 2 := by
    convert norm_logZeta_le_log_one_add_inv (δ := 1) (by norm_num) (s := z₀) (by norm_num [z₀]) using 1 <;> norm_num
  have hf : DifferentiableOn ℂ riemannZeta (ball z₀ 6) := by
    intro z hz
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    intro he
    have hx := (disk_coordinates hz).2.1
    rw [he, Complex.one_im] at hx
    linarith
  have hi (z : ℂ) (hz : z ∈ ball z₀ (3 / 2)) : Real.log ‖riemannZeta z / riemannZeta z₀‖ ≤ Real.log 6 := by
    have hσ : 3 / 2 < z.re := by linarith [(disk_coordinates hz).1]
    have h := norm_riemannZeta_le_of_one_lt_re (by linarith : 1 < z.re) z.im
    rw [Complex.re_add_im] at h
    have h₁ : ‖riemannZeta z‖ ≤ 3 := h.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    have h₂ : ‖riemannZeta z₀‖⁻¹ ≤ 2 := by
      have h' := inv_norm_riemannZeta_le_of_one_lt_re (by norm_num : (1 : ℝ) < 3) T
      change ‖riemannZeta (3 + (T : ℂ) * I)‖⁻¹ ≤ 2
      norm_num at h' ⊢
      linarith
    apply Real.log_le_log (norm_pos_iff.mpr (div_ne_zero (hn z (ball_subset_ball (by norm_num) hz)) hcenter))
    rw [norm_div, div_eq_mul_inv]
    exact (mul_le_mul h₁ h₂ (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨h, hh, h₀, he, hd, _, H₅, Hq⟩ := exists_interpolated_log_on_ball
    (r₁ := 1) (S := 3 / 2) (r₃ := 5) (R := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 6)) (mul_pos hA hL₀) hf hn hi
    (fun z hw => HA hT hL z hw (hn z hw))
  refine ⟨fun z => h z + logZeta z₀, hh.add_const _, by simp only [h₀, zero_add], ?_, ?_, ?_, ?_⟩
  · intro z hball
    change Complex.exp (h z + logZeta z₀) = riemannZeta z
    rw [Complex.exp_add, he z hball, exp_logZeta center, div_mul_cancel₀ _ hcenter]
  · intro z hball
    simpa using hd z hball
  · intro z hball
    have hb : ‖h z‖ ≤ B * Real.log T := by
      convert H₅ z hball using 1 <;> dsimp [B] <;> ring
    apply (norm_add_le ..).trans
    nlinarith only [hb, hz, le_mul_of_one_le_right h2.le hL,
      mul_le_mul_of_nonneg_right (le_max_left B D) hL₀.le]
  · intro z hball
    have hb : ‖h z‖ ≤ D * (Real.log T) ^ β := by
      have hj := Hq (q := 4) (by norm_num) (by norm_num) z hball
      convert hj using 1
      dsimp only [D, M, B, β, zetaDiskLogExponent]
      norm_num
      rw [show 10 * (A * Real.log T) = 10 * A * Real.log T by ring,
        Real.mul_rpow (by positivity : 0 ≤ 10 * A) hL₀.le]
      ring
    apply (norm_add_le ..).trans
    nlinarith only [hb, hz, le_mul_of_one_le_right h2.le (Real.one_le_rpow hL hβ.le),
      mul_le_mul_of_nonneg_right (le_max_right B D) (Real.rpow_nonneg hL₀.le β)]

end AnalyticNumberTheory.RiemannZeta
