import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BorelCaratheodory
import AnalyticNumberTheory.RiemannZeta.ReflectedGrowth
import AnalyticNumberTheory.RiemannZeta.RegularLogDerivative

/-! # The regular logarithmic derivative to the right of a zero-free boundary -/

noncomputable section

open Complex Real Set Metric
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.RiemannZeta

private theorem pole_removed {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]

private theorem center_lower (t : ℝ) : 1 ≤ ‖riemannZeta₁ (3 + (t : ℂ) * I)‖ := by
  rw [pole_removed (by intro h; have := congrArg Complex.re h; norm_num at this), norm_mul]
  have hc := Complex.abs_re_le_norm (3 + (t : ℂ) * I - 1)
  have hz := norm_riemannZeta_ge_of_one_lt_re (σ := 3) (by norm_num) t
  norm_num at hc hz
  have h := mul_le_mul hc hz (by norm_num) (norm_nonneg _)
  linarith

private theorem strip_growth :
    ∃ K : ℝ, 0 < K ∧ ∀ {s : ℂ}, s.re ∈ Icc (-2 : ℝ) 8 → ‖riemannZeta₁ s‖ ≤ K * (|s.im| + 2) ^ 5 := by
  obtain ⟨A, hA, H⟩ := norm_riemannZeta_half_plane_polynomial (l := -2) (by norm_num)
  obtain ⟨v, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) 12).exists_isMaxOn (nonempty_closedBall.mpr (by norm_num))
    differentiable_riemannZeta₁.continuous.norm.continuousOn
  let K := max (1 + ‖riemannZeta₁ v‖) (4 * A)
  have hK : 0 < K := (show 0 < 1 + ‖riemannZeta₁ v‖ by positivity).trans_le (le_max_left ..)
  refine ⟨K, hK, fun {s} hs => ?_⟩
  let X := |s.im| + 2
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg s.im]
  rcases le_or_gt 2 |s.im| with hi | hi
  · have hne : s ≠ 1 := by intro he; norm_num [he] at hi
    have h₁ : ‖s - 1‖ ≤ 4 * X := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
      have hb : |s.re - 1| ≤ 7 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp [X]; linarith [abs_nonneg s.im]
    have h₂ := H hs.1 hi
    have he : X ^ ((3 : ℝ) / 2 - -2) ≤ X ^ 4 :=
      (Real.rpow_le_rpow_of_exponent_le hX (show (3 : ℝ) / 2 - -2 ≤ ((4 : ℕ) : ℝ) by norm_num)).trans_eq (Real.rpow_natCast ..)
    rw [pole_removed hne, norm_mul]
    calc
      _ ≤ (4 * X) * (A * X ^ 4) := mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left he hA.le)) (norm_nonneg _) (by linarith)
      _ = (4 * A) * X ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (by linarith) _)
  · have hnorm : ‖s‖ ≤ 12 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
      have h : |s.re| ≤ 8 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      linarith)
    have hm := hmax (show s ∈ closedBall (0 : ℂ) 12 by simpa using hnorm)
    exact (show ‖riemannZeta₁ s‖ ≤ 1 + ‖riemannZeta₁ v‖ by change ‖riemannZeta₁ s‖ ≤ ‖riemannZeta₁ v‖ at hm; linarith).trans
      ((le_max_left ..).trans (le_mul_of_one_le_right hK.le (one_le_pow₀ hX)))

/-- The pole-removed zeta function, normalized at 3+it, has a uniform
polynomial majorant on the disk of radius five, including small heights. -/
theorem norm_riemannZeta₁_on_height_disk :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : ℝ) (z : ℂ), z ∈ ball (3 + (t : ℂ) * I) 5 →
      ‖riemannZeta₁ z / riemannZeta₁ (3 + (t : ℂ) * I)‖ ≤ K * (|t| + 2) ^ 5 := by
  obtain ⟨C, hC, H⟩ := strip_growth
  refine ⟨C * 4 ^ 5, by positivity, fun t z hz => ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  have hr := (Complex.abs_re_le_norm _).trans_lt hz
  have hi := (Complex.abs_im_le_norm _).trans_lt hz
  simp at hr hi
  have hs : z.re ∈ Icc (-2 : ℝ) 8 := ⟨by linarith [(abs_lt.mp hr).1], by linarith [(abs_lt.mp hr).2]⟩
  have ht := (abs_sub_abs_le_abs_sub z.im t).trans_lt hi
  have hcmp : |z.im| + 2 ≤ 4 * (|t| + 2) := by linarith [abs_nonneg t]
  calc
    _ ≤ ‖riemannZeta₁ z‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) (center_lower t)
    _ ≤ C * (|z.im| + 2) ^ 5 := H hs
    _ ≤ C * (4 * (|t| + 2)) ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcmp 5) hC.le
    _ = _ := by ring

/-- In a zero-free half-plane Re(s)>θ the regular logarithmic derivative
is bounded by C log(|t|+2)/(σ−θ)² throughout θ<σ≤2. A single constant
works for every boundary −2≤θ≤1 and all real heights. -/
theorem norm_logDeriv_riemannZeta₁_of_zero_free_half_plane :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ : ℝ}, θ ∈ Icc (-2 : ℝ) 1 →
      (∀ z : ℂ, θ < z.re → riemannZeta₁ z ≠ 0) → ∀ {s : ℂ}, θ < s.re → s.re ≤ 2 →
        ‖logDeriv riemannZeta₁ s‖ ≤ C / (s.re - θ) ^ 2 * Real.log (|s.im| + 2) := by
  obtain ⟨K, hK, H⟩ := norm_riemannZeta₁_on_height_disk
  let A := |Real.log K| / Real.log 2 + 5
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨20 * A, by positivity, fun {θ} hθ hn {s} hσ hσ₂ => ?_⟩
  let z₀ := 3 + (s.im : ℂ) * I
  let R := 3 - θ
  let r := 3 - s.re
  let X := |s.im| + 2
  have hX : 2 ≤ X := by dsimp [X]; linarith [abs_nonneg s.im]
  have hX₀ : 0 < X := by linarith
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r, R]; linarith
  have hR : R ≤ 5 := by dsimp [R]; linarith [hθ.1]
  have hw : s ∈ closedBall z₀ r := by
    rw [mem_closedBall, dist_eq_norm, show s - z₀ = ((s.re - 3 : ℝ) : ℂ) by apply Complex.ext <;> simp [z₀],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : s.re - 3 ≤ 0)]
    dsimp [r]; linarith
  have hne (z : ℂ) (hz : z ∈ ball z₀ R) : riemannZeta₁ z ≠ 0 := by
    rw [mem_ball, dist_eq_norm] at hz
    have h := (Complex.abs_re_le_norm _).trans_lt hz
    simp [z₀, R] at h
    exact hn z (by linarith [(abs_lt.mp h).1])
  have hbound := landau_logDeriv_le_of_ne_zero hr hrR differentiable_riemannZeta₁.differentiableOn hne
    (fun z hz => H s.im z (ball_subset_ball hR hz)) hw
  have hlog : Real.log (K * X ^ 5) ≤ A * Real.log X := by
    rw [Real.log_mul hK.ne' (pow_pos hX₀ 5).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left hl (div_nonneg (abs_nonneg (Real.log K)) h2.le)
    rw [div_mul_cancel₀ _ h2.ne'] at h
    dsimp only [A]
    norm_num
    linarith [le_abs_self (Real.log K)]
  have hden : R - r = s.re - θ := by dsimp [R, r]; ring
  rw [hden] at hbound
  have hp : 0 < (s.re - θ) ^ 2 := pow_pos (sub_pos.mpr hσ) _
  apply hbound.trans
  calc
    _ ≤ (2 * (R + r) / (s.re - θ) ^ 2) * (A * Real.log X) :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg (by linarith) hp.le)
    _ ≤ (20 / (s.re - θ) ^ 2) * (A * Real.log X) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hp.le) (mul_nonneg hA.le (h2.trans_le hl).le)
    _ = _ := by ring

end AnalyticNumberTheory.RiemannZeta
