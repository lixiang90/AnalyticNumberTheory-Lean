import AnalyticNumberTheory.RiemannZeta.LogarithmDiskWidth

/-! # Littlewood's logarithm bound on a strip approaching the critical line -/

noncomputable section

open Complex Set Filter
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.RiemannZeta

/-- Three-circles interpolation with variable radius r and critical-line margin δ.
The constant is independent of both parameters. -/
theorem norm_slitLogZeta_le_interpolated_width (hRH : RiemannHypothesisProp) :
    ∃ D > 0, ∀ (s : ℂ) {δ r : ℝ}, 0 < δ → δ ≤ 1/2 → 1 ≤ r → 2*r+8 ≤ |s.im| →
      1/2+δ ≤ s.re → s.re ≤ 1 →
      ‖slitLogZeta hRH s‖ ≤ (D/δ)*(Real.log |s.im|)^(2-2*s.re+2*δ+1/r) := by
  obtain ⟨B, hB, HB⟩ := norm_slitLogZeta_right_of_width hRH
  let D := max 1 (2*B)
  have hD := (zero_lt_one.trans_le (le_max_left _ _) : 0 < D)
  refine ⟨D, hD, ?_⟩
  intro s δ r hδ hδ₁ hr ht hs hs₁
  let c := r+(1+δ)
  let R := r+1/2+δ/2
  let z : ℂ := ⟨c,s.im⟩
  let a := 1+δ-s.re
  let L := Real.log |s.im|
  let M := D/δ
  have hr₀ := zero_lt_one.trans_le hr
  have ht₀ : 0 < |s.im| := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le ht₀).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have hM : 0 < M := div_pos hD hδ
  have hR : r+1/2 < R := by dsimp only [R]; linarith
  have hdiff := differentiableOn_slitLogZeta_ball hRH (z := z) (R := R)
    (by change 1/2 < c-R; dsimp only [c,R]; linarith) (by change R < |s.im|; dsimp only [R]; linarith)
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have ha₂ : a ≤ 1/2 := by dsimp only [a]; linarith
  have hnorm : ‖s-z‖ = r+a := by
    rw [show s-z = ((s.re-c : ℝ) : ℂ) by apply Complex.ext <;> simp [z], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by dsimp only [c]; linarith)]
    dsimp only [a,c]
    ring
  have hinner (v : ℂ) (hv : v ∈ Metric.sphere z r) : ‖slitLogZeta hRH v‖ ≤ M := by
    rw [Metric.mem_sphere, dist_eq_norm] at hv
    have h := Complex.abs_re_le_norm (v-z)
    rw [Complex.sub_re, hv] at h
    change |v.re-c| ≤ r at h
    have hvδ : 1+δ ≤ v.re := by dsimp only [c] at h; linarith [(abs_le.mp h).1]
    rw [slitLogZeta_eq_logZeta hRH (by linarith)]
    apply (norm_logZeta_le_log_one_add_inv hδ hvδ).trans
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+δ⁻¹)
    exact ((by linarith only [hlog] : Real.log (1+δ⁻¹) ≤ δ⁻¹).trans_eq (one_div δ).symm).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hδ.le)
  have houter (v : ℂ) (hv : v ∈ Metric.sphere z (r+1/2)) : ‖slitLogZeta hRH v‖ ≤ M*L := by
    rw [Metric.mem_sphere, dist_eq_norm] at hv
    have hx := Complex.abs_re_le_norm (v-z)
    have hy := Complex.abs_im_le_norm (v-z)
    rw [Complex.sub_re, hv] at hx
    rw [Complex.sub_im, hv] at hy
    change |v.re-c| ≤ r+1/2 at hx
    change |v.im-s.im| ≤ r+1/2 at hy
    have hh := abs_sub_abs_le_abs_sub v.im s.im
    have hh' := abs_sub_abs_le_abs_sub s.im v.im
    rw [abs_sub_comm s.im v.im] at hh'
    have hside : 1/2+δ ≤ v.re := by dsimp only [c] at hx; linarith [(abs_le.mp hx).1]
    have hi : 4 ≤ |v.im| := by linarith
    have hi' : |v.im| ≤ |s.im|^2 := by
      have h₂ : 2 ≤ |s.im| := by linarith
      nlinarith only [hh, hy, ht, mul_nonneg ht₀.le (sub_nonneg.mpr h₂), hr]
    have hlog : Real.log |v.im| ≤ 2*L := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < |v.im|) hi'
    calc
      _ ≤ B*(Real.log |v.im|/δ) := HB hδ hδ₁ hi hside
      _ ≤ B*((2*L)/δ) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hδ.le) hB.le
      _ = (2*B)/δ*L := by ring
      _ ≤ M*L := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hδ.le) (zero_le_one.trans hL)
  let θ := Real.log ((r+a)/r)/Real.log ((r+1/2)/r)
  have hθ : θ ≤ 2-2*s.re+2*δ+1/r := by
    apply (three_circles_exponent_le hr₀ ha).trans
    have hdiv := div_le_div_of_nonneg_right (show a ≤ 1 by linarith) hr₀.le
    dsimp only [a] at *
    linarith
  have hh := hadamard_three_circles_annulus hr₀ (by linarith : r < r+1/2) hR hM
    (mul_pos hM (zero_lt_one.trans_le hL)) hdiff hinner houter (w := s)
    (by rw [hnorm]; linarith) (by rw [hnorm]; linarith)
  rw [hnorm] at hh
  change ‖slitLogZeta hRH s‖ ≤ M^(1-θ)*(M*L)^θ at hh
  rw [Real.mul_rpow hM.le (zero_le_one.trans hL), ← mul_assoc, ← Real.rpow_add hM,
    sub_add_cancel, Real.rpow_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hθ) hM.le)

/-- Under RH, for all sufficiently large positive or negative heights and
1/2+1/log log |t| ≤ σ ≤ 1, the Euler logarithm is bounded by an absolute constant
times (log log |t|)(log |t|)^(2−2σ), uniformly down to the moving left endpoint. -/
theorem norm_slitLogZeta_le_log_rpow_moving_strip (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∃ T₀ > 0, ∀ s : ℂ, T₀ ≤ |s.im| → 1/2+1/Real.log (Real.log |s.im|) ≤ s.re →
      s.re ≤ 1 → ‖slitLogZeta hRH s‖ ≤ C*Real.log (Real.log |s.im|)*(Real.log |s.im|)^(2-2*s.re) := by
  obtain ⟨D, hD, H⟩ := norm_slitLogZeta_le_interpolated_width hRH
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) 4
  refine ⟨D*Real.exp 3, by positivity, max 32 T, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro s ht hs hs₁
  let L := Real.log |s.im|
  let r := Real.log L
  have hr : 4 ≤ r := hT _ ((le_max_right _ _).trans ht)
  have hr₀ : 0 < r := by linarith
  have ht₃₂ : 32 ≤ |s.im| := (le_max_left _ _).trans ht
  have ht₀ : 0 < |s.im| := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hheight : 2*r+8 ≤ |s.im| := by
    have h₁ := Real.log_le_sub_one_of_pos (div_pos ht₀ (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div ht₀.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have h₃ := Real.log_le_sub_one_of_pos hL
    change r ≤ L-1 at h₃
    change L-Real.log 4 ≤ |s.im|/4-1 at h₁
    linarith
  have hδ := one_div_pos.mpr hr₀
  have hδ₁ : 1/r ≤ 1/2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hh := H s hδ hδ₁ (by linarith : 1 ≤ r) hheight hs hs₁
  have hex : L^(3/r) = Real.exp 3 := by
    rw [Real.rpow_def_of_pos hL]
    change Real.exp (r*(3/r)) = Real.exp 3
    congr 1
    field_simp
  change ‖slitLogZeta hRH s‖ ≤ D/(1/r)*L^(2-2*s.re+2*(1/r)+1/r) at hh
  rw [show 2-2*s.re+2*(1/r)+1/r = (2-2*s.re)+3/r by ring, Real.rpow_add hL, hex] at hh
  apply hh.trans_eq
  change D/(1/r)*(L^(2-2*s.re)*Real.exp 3) = D*Real.exp 3*r*L^(2-2*s.re)
  simp only [div_div_eq_mul_div, div_one]
  ring

end AnalyticNumberTheory.RiemannZeta
