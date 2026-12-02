import AnalyticNumberTheory.RiemannZeta.LogarithmicGrowthUnderRH
import AnalyticNumberTheory.RiemannZeta.RieszDetectorKernel

/-! # Dependence of a zeta logarithm bound on the distance to the critical line -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.RiemannZeta

/-- On the disk of radius 3/2−δ centered at 2+it, the Euler-normalized logarithm
is O(log |t| / δ) under RH, uniformly in both the height and the margin δ. -/
theorem norm_slitLogZeta_disk_le_log_div_width (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ {δ t : ℝ}, 0 < δ → δ ≤ 1/2 → 4 ≤ |t| →
      ∀ w ∈ Metric.closedBall (⟨2,t⟩ : ℂ) (3/2-δ),
        ‖slitLogZeta hRH w‖ ≤ C*(Real.log |t|/δ) := by
  obtain ⟨B, hB, HB⟩ := riemannZeta_halfplane_linear_bound
  let K := max 1 (2*B)
  let A := 1+Real.log K
  let M := max 1 (Real.log ‖riemannZeta 2‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ := zero_lt_one.trans_le hK
  have hlogK := Real.log_nonneg hK
  have hA : 0 < A := by dsimp only [A]; linarith
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨6*(A+M), by linarith, ?_⟩
  intro δ t hδ hδ₁ ht w hw
  let z : ℂ := ⟨2,t⟩
  let r := 3/2-δ
  let R := 3/2-δ/2
  let L := Real.log |t|
  have ht₀ : 0 < |t| := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le ht₀).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r,R]; linarith
  have hdiff := differentiableOn_slitLogZeta_ball hRH (z := z) (R := R)
    (by change 1/2 < 2-(3/2-δ/2); linarith) (by change 3/2-δ/2 < |t|; linarith)
  have hre (v : ℂ) (hv : v ∈ Metric.ball z R) : (slitLogZeta hRH v).re ≤ A*L := by
    obtain ⟨hx, hy, hy'⟩ := re_abs_im_bounds_of_mem_ball hv
    change 2-R < v.re at hx
    change |t|-R < |v.im| at hy
    change |v.im| < |t|+R at hy'
    have hs : 1/2 < v.re := by dsimp only [R] at hx; linarith
    have hi : 2 ≤ |v.im| := by dsimp only [R] at hy; linarith
    have hne : v ≠ 1 := by rintro rfl; norm_num at hi
    have hnorm : ‖riemannZeta v‖ ≤ K*|t| := calc
      _ ≤ B*(|v.im|+2) := HB hs.le hi
      _ ≤ B*(2*|t|) := mul_le_mul_of_nonneg_left (by dsimp only [R] at hy'; linarith) hB
      _ = (2*B)*|t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht₀.le
    rw [show (slitLogZeta hRH v).re = Real.log ‖riemannZeta v‖ by
      rw [← exp_slitLogZeta hRH hs hne, Complex.norm_exp, Real.log_exp]]
    apply (Real.log_le_log (norm_pos_iff.mpr (riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH v hs)) hnorm).trans
    rw [Real.log_mul hK₀.ne' ht₀.ne']
    change Real.log K+L ≤ (1+Real.log K)*L
    linarith only [le_mul_of_one_le_right hlogK hL]
  have hcenter : ‖slitLogZeta hRH z‖ ≤ M := by
    rw [slitLogZeta_eq_logZeta hRH (by norm_num [z])]
    exact (norm_logZeta_le_log_norm_riemannZeta (a := 2) (by norm_num) (by simp [z])).trans (le_max_right _ _)
  have h := borel_caratheodory_on_closedBall hr hrR (mul_nonneg hA.le (zero_le_one.trans hL)) hdiff hre hw
  have hd : R-r = δ/2 := by dsimp [R,r]; ring
  have hcoef {v : ℝ} (hv : v ≤ 3) : v/(R-r) ≤ 6/δ := by
    rw [hd, div_le_div_iff₀ (half_pos hδ) hδ]
    linarith only [mul_le_mul_of_nonneg_right hv hδ.le]
  have hp := hcoef (by dsimp [r]; linarith : 2*r ≤ 3)
  have hq := hcoef (by dsimp [R,r]; linarith : R+r ≤ 3)
  have hML := hcenter.trans (le_mul_of_one_le_right (zero_le_one.trans hM) hL)
  apply h.trans ((add_le_add (mul_le_mul_of_nonneg_right hp (mul_nonneg hA.le (zero_le_one.trans hL)))
    (mul_le_mul hq hML (norm_nonneg _) (by positivity))).trans_eq ?_)
  change 6/δ*(A*L)+6/δ*(M*L) = 6*(A+M)*(L/δ)
  ring

/-- A margin δ to the right of the critical line gives a global horizontal
bound O(log |Im s| / δ), including the whole Euler-product half-plane. -/
theorem norm_slitLogZeta_right_of_width (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ {δ : ℝ} {s : ℂ}, 0 < δ → δ ≤ 1/2 → 4 ≤ |s.im| →
      1/2+δ ≤ s.re → ‖slitLogZeta hRH s‖ ≤ C*(Real.log |s.im|/δ) := by
  obtain ⟨B, hB, HB⟩ := norm_slitLogZeta_disk_le_log_div_width hRH
  let M := max 1 (Real.log ‖riemannZeta 2‖)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨max B M, hB.trans_le (le_max_left _ _), ?_⟩
  intro δ s hδ hδ₁ ht hs
  have hL : 1 ≤ Real.log |s.im| := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hQ : 1 ≤ Real.log |s.im|/δ := (one_le_div hδ).mpr (by linarith)
  rcases le_or_gt s.re 2 with h | h
  · have hw : s ∈ Metric.closedBall (⟨2,s.im⟩ : ℂ) (3/2-δ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show s-(⟨2,s.im⟩ : ℂ) = ((s.re-2 : ℝ) : ℂ) by
        apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    exact (HB hδ hδ₁ ht s hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hQ))
  · rw [slitLogZeta_eq_logZeta hRH (by linarith)]
    have hh := norm_logZeta_le_log_norm_riemannZeta (a := 2) (by norm_num) h.le
    exact (hh.trans ((le_max_right _ _ : _ ≤ M).trans (le_max_right _ _))).trans
      (le_mul_of_one_le_right (hB.trans_le (le_max_left _ _)).le hQ)

end AnalyticNumberTheory.RiemannZeta
