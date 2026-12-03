import AnalyticNumberTheory.RiemannZeta.ZeroFreeDiskLog

/-! # Bounded gaps between zero ordinates from a local zero-free disk argument -/

noncomputable section

open Complex Real Set Metric Filter
namespace AnalyticNumberTheory.RiemannZeta

/-- A zero-free disk about 3+iT would force |ζ(-1+iT)| ≤ T^ε for every
fixed ε > 0 at all sufficiently large heights. -/
theorem subpower_growth_of_zero_free_zeta_disk {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∀ z ∈ ball (3 + (T : ℂ) * I) 6, riemannZeta z ≠ 0) →
      ‖riemannZeta (-1 + (T : ℂ) * I)‖ ≤ T ^ ε := by
  obtain ⟨C, hC, H⟩ := exists_log_riemannZeta_on_zero_free_disk
  let β := zetaDiskLogExponent
  have hβ : 0 < 1 - β := sub_pos.mpr zetaDiskLogExponent_mem_Ioo.2
  have hlim := (tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop
  filter_upwards [H, hlim.eventually_ge_atTop (C / ε), Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with T hT hlarge hlog ht
  intro hn
  obtain ⟨g, _, _, he, _, _, H₄⟩ := hT hn
  let w := -1 + (T : ℂ) * I
  have hw : w ∈ closedBall (3 + (T : ℂ) * I) 4 := by
    rw [mem_closedBall, dist_eq_norm, show w - (3 + (T : ℂ) * I) = -4 by dsimp [w]; ring]
    norm_num
  have hc : C ≤ ε * (Real.log T) ^ (1 - β) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hlarge
  have hsub := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hlog.le β)
  rw [mul_assoc, ← Real.rpow_add hlog, sub_add_cancel, Real.rpow_one] at hsub
  change ‖riemannZeta w‖ ≤ _
  rw [← he w (closedBall_subset_ball (by norm_num) hw), Complex.norm_exp, Real.rpow_def_of_pos ht]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((H₄ w hw).trans (hsub.trans_eq (mul_comm ..))))

/-- Every disk of radius six about 3+iT contains a zeta zero when T is
sufficiently large. This uses the functional equation and a local
logarithm estimate, independently of zero-counting asymptotics. -/
theorem eventually_exists_zero_in_zeta_disk :
    ∀ᶠ T : ℝ in atTop, ∃ ρ ∈ ball (3 + (T : ℂ) * I) 6, riemannZeta ρ = 0 := by
  obtain ⟨c, _, hc, _, H⟩ := norm_riemannZeta_left_vertical_line (σ := -1) (by norm_num)
  filter_upwards [subpower_growth_of_zero_free_zeta_disk (ε := 1 / 2) (by norm_num),
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (1 / c)] with T hu ht hT
  by_contra! hn
  have ht₀ : 0 < T := by linarith
  have hl := (H (t := T) (by rwa [abs_of_pos ht₀])).1
  rw [abs_of_pos ht₀, show 1 / 2 - (-1 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add ht₀, Real.rpow_one, ← mul_assoc] at hl
  have hu' := hu hn
  push_cast at hl
  have he : (c * T) * T ^ (1 / 2 : ℝ) ≤ 1 * T ^ (1 / 2 : ℝ) := by simpa using hl.trans hu'
  have hbig := (div_lt_iff₀ hc).mp hT
  linarith only [le_of_mul_le_mul_right he (Real.rpow_pos_of_pos ht₀ _), hbig, mul_comm c T]

/-- Every sufficiently high open height interval of length twelve contains
the positive ordinate of a nontrivial zeta zero, with no counting formula
or hypothesis on the location of zeros inside the critical strip. -/
theorem eventually_exists_zeta_zero_in_twelve :
    ∀ᶠ T : ℝ in atTop, ∃ ρ ∈ CriticalStripZeros, ρ.im ∈ Ioo T (T + 12) := by
  obtain ⟨L, H⟩ := eventually_atTop.mp eventually_exists_zero_in_zeta_disk
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (1 : ℝ)] with T hL hT
  obtain ⟨ρ, hρ, hz⟩ := H (T + 6) (by linarith)
  rw [mem_ball, dist_eq_norm] at hρ
  have hi := (Complex.abs_im_le_norm _).trans_lt hρ
  have he : (ρ - (3 + ((T + 6 : ℝ) : ℂ) * I)).im = ρ.im - (T + 6) := by simp
  rw [he, abs_lt] at hi
  have htime : ρ.im ∈ Ioo T (T + 12) := ⟨by linarith [hi.1], by linarith [hi.2]⟩
  refine ⟨ρ, ⟨hz, nontrivial_zero_re_mem_Ioo hz ?_⟩, htime⟩
  rintro ⟨n, hn⟩
  have hi₀ := congrArg Complex.im hn
  norm_num [Complex.mul_im] at hi₀
  linarith [htime.1]

/-- Any sufficiently high open interval avoiding every nontrivial zero
ordinate has length strictly less than twelve. In particular this bounds
the gaps between consecutive distinct positive zero ordinates. -/
theorem eventually_zeta_zero_gap_lt_twelve :
    ∀ᶠ T : ℝ in atTop, ∀ {U : ℝ}, (∀ ρ ∈ CriticalStripZeros, ρ.im ∉ Ioo T U) → U - T < 12 := by
  filter_upwards [eventually_exists_zeta_zero_in_twelve] with T H
  intro U hn
  obtain ⟨ρ, hz, hρ⟩ := H
  have hU : U ≤ ρ.im := le_of_not_gt (fun h => hn ρ hz ⟨hρ.1, h⟩)
  linarith [hρ.2]

end AnalyticNumberTheory.RiemannZeta
