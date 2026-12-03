import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof

/-! # Hadamard interpolation on concentric circles -/

noncomputable section

open Complex Real Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- **Hadamard's Three-Circles Theorem** on an annulus `{w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃}`
for a holomorphic function on `Metric.ball z₀ R` (`0 < r₁ < r₃ < R`). -/
theorem norm_le_three_circles_annulus {h : ℂ → ℂ} {z₀ : ℂ} {r₁ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R) (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hh : DifferentiableOn ℂ h (Metric.ball z₀ R))
    (hbd₁ : ∀ w ∈ Metric.sphere z₀ r₁, ‖h w‖ ≤ M₁)
    (hbd₃ : ∀ w ∈ Metric.sphere z₀ r₃, ‖h w‖ ≤ M₃)
    {w : ℂ} (hw₁ : r₁ ≤ ‖w - z₀‖) (hw₃ : ‖w - z₀‖ ≤ r₃) :
    let θ := Real.log (‖w - z₀‖ / r₁) / Real.log (r₃ / r₁)
    ‖h w‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := by
  intro θ
  let σ₁ : ℝ := Real.log r₁
  let σ₂ : ℝ := Real.log r₃
  have hσ₁₂ : σ₁ < σ₂ := Real.log_lt_log hr₁ hr₁₃
  have hden_pos : 0 < σ₂ - σ₁ := sub_pos.mpr hσ₁₂
  let k : ℝ := (Real.log M₃ - Real.log M₁) / (σ₂ - σ₁)
  let b : ℝ := (σ₂ * Real.log M₁ - σ₁ * Real.log M₃) / (σ₂ - σ₁)
  have hk_left : k * σ₁ + b = Real.log M₁ := by
    dsimp only [k, b]
    field_simp [hden_pos.ne']
    ring
  have hk_right : k * σ₂ + b = Real.log M₃ := by
    dsimp only [k, b]
    field_simp [hden_pos.ne']
    ring
  let G : ℂ → ℂ := fun s ↦ h (z₀ + Complex.exp s) * Complex.exp (-((k : ℂ) * s + (b : ℂ)))
  have hmap_ball : ∀ s ∈ verticalStripClosed σ₁ σ₂, z₀ + Complex.exp s ∈ Metric.ball z₀ R := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact lt_of_le_of_lt
      (by simpa [σ₂, Real.exp_log (lt_trans hr₁ hr₁₃)] using Real.exp_le_exp.mpr hs.2)
      hr₃R
  have hG_diff_closed : DifferentiableOn ℂ G (verticalStripClosed σ₁ σ₂) := by
    intro s hs
    have hball : z₀ + Complex.exp s ∈ Metric.ball z₀ R := hmap_ball s hs
    have hh_at : DifferentiableAt ℂ h (z₀ + Complex.exp s) :=
      hh.differentiableAt (Metric.isOpen_ball.mem_nhds hball)
    have hexp_at : DifferentiableAt ℂ (fun u : ℂ ↦ z₀ + Complex.exp u) s :=
      (Complex.differentiable_exp s).const_add z₀
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ h (z₀ + Complex.exp u)) s := hh_at.comp s hexp_at
    have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.exp (-((k : ℂ) * u + (b : ℂ)))) s :=
      ((differentiableAt_id.const_mul (k : ℂ)).add_const (b : ℂ)).neg.cexp
    exact (h1.mul h2).differentiableWithinAt
  have hG_diffCont : DiffContOnCl ℂ G (verticalStripOpen σ₁ σ₂) := by
    have hsub : closure (verticalStripOpen σ₁ σ₂) ⊆ verticalStripClosed σ₁ σ₂ :=
      (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
        (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
    exact ⟨hG_diff_closed.mono (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩),
      hG_diff_closed.continuousOn.mono hsub⟩
  have hcomp_bd : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Metric.closedBall z₀ r₃, ‖h u‖ ≤ K := by
    have hsub : Metric.closedBall z₀ r₃ ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hr₃R
    obtain ⟨u, _, hu_max⟩ := (isCompact_closedBall z₀ r₃).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (lt_trans hr₁ hr₁₃).le)
      (hh.continuousOn.norm.mono hsub)
    exact ⟨‖h u‖, norm_nonneg _, fun v hv ↦ hu_max hv⟩
  obtain ⟨K, hK_nn, hK_bd⟩ := hcomp_bd
  let A : ℝ := K * Real.exp (|k| * max |σ₁| |σ₂| + |b|)
  have hA_nn : 0 ≤ A := by positivity
  have hG_strip_bd : ∀ s ∈ verticalStripOpen σ₁ σ₂,
      ‖G s‖ ≤ A * Real.exp (0 * Real.exp (0 * |s.im|)) := by
    intro s hs
    have hs_cl : s ∈ verticalStripClosed σ₁ σ₂ := ⟨hs.1.le, hs.2.le⟩
    have hdist : z₀ + Complex.exp s ∈ Metric.closedBall z₀ r₃ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      simpa [σ₂, Real.exp_log (lt_trans hr₁ hr₁₃)] using Real.exp_le_exp.mpr hs_cl.2
    have hnorm_h : ‖h (z₀ + Complex.exp s)‖ ≤ K := hK_bd _ hdist
    have hs_abs : |s.re| ≤ max |σ₁| |σ₂| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le σ₁, le_max_left |σ₁| |σ₂|, hs_cl.1],
        by linarith [le_abs_self σ₂, le_max_right |σ₁| |σ₂|, hs_cl.2]⟩
    have hexp_bd : ‖Complex.exp (-((k : ℂ) * s + (b : ℂ)))‖ ≤
        Real.exp (|k| * max |σ₁| |σ₂| + |b|) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-((k : ℂ) * s + (b : ℂ))).re = -(k * s.re + b) := by simp
      rw [hre]
      calc
        -(k * s.re + b) ≤ |k * s.re + b| := neg_le_abs _
        _ ≤ |k * s.re| + |b| := abs_add_le _ _
        _ = |k| * |s.re| + |b| := by rw [abs_mul]
        _ ≤ |k| * max |σ₁| |σ₂| + |b| := by gcongr
    have hmul := mul_le_mul hnorm_h hexp_bd (norm_nonneg _) hK_nn
    simpa [G, A] using hmul
  have hline₁ : ∀ t : ℝ, ‖G ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
    intro t
    have hsph : z₀ + Complex.exp ((σ₁ : ℂ) + (t : ℂ) * I) ∈ Metric.sphere z₀ r₁ := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      simp [σ₁, Real.exp_log hr₁]
    have hh_le : ‖h (z₀ + Complex.exp ((σ₁ : ℂ) + (t : ℂ) * I))‖ ≤ M₁ := hbd₁ _ hsph
    have hexp_eq : ‖Complex.exp (-((k : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I) + (b : ℂ)))‖ = M₁⁻¹ := by
      rw [Complex.norm_exp]
      have hre : (-((k : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I) + (b : ℂ))).re = -(k * σ₁ + b) := by
        simp
      rw [hre, hk_left, Real.exp_neg, Real.exp_log hM₁]
    calc
      ‖G ((σ₁ : ℂ) + (t : ℂ) * I)‖
          = ‖h (z₀ + Complex.exp ((σ₁ : ℂ) + (t : ℂ) * I))‖ *
            ‖Complex.exp (-((k : ℂ) * ((σ₁ : ℂ) + (t : ℂ) * I) + (b : ℂ)))‖ := norm_mul _ _
      _ ≤ M₁ * M₁⁻¹ := by rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hh_le (by positivity)
      _ = 1 := mul_inv_cancel₀ hM₁.ne'
  have hline₂ : ∀ t : ℝ, ‖G ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
    intro t
    have hsph : z₀ + Complex.exp ((σ₂ : ℂ) + (t : ℂ) * I) ∈ Metric.sphere z₀ r₃ := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      simp [σ₂, Real.exp_log (lt_trans hr₁ hr₁₃)]
    have hh_le : ‖h (z₀ + Complex.exp ((σ₂ : ℂ) + (t : ℂ) * I))‖ ≤ M₃ := hbd₃ _ hsph
    have hexp_eq : ‖Complex.exp (-((k : ℂ) * ((σ₂ : ℂ) + (t : ℂ) * I) + (b : ℂ)))‖ = M₃⁻¹ := by
      rw [Complex.norm_exp]
      have hre : (-((k : ℂ) * ((σ₂ : ℂ) + (t : ℂ) * I) + (b : ℂ))).re = -(k * σ₂ + b) := by
        simp
      rw [hre, hk_right, Real.exp_neg, Real.exp_log hM₃]
    calc
      ‖G ((σ₂ : ℂ) + (t : ℂ) * I)‖
          = ‖h (z₀ + Complex.exp ((σ₂ : ℂ) + (t : ℂ) * I))‖ *
            ‖Complex.exp (-((k : ℂ) * ((σ₂ : ℂ) + (t : ℂ) * I) + (b : ℂ)))‖ := norm_mul _ _
      _ ≤ M₃ * M₃⁻¹ := by rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hh_le (by positivity)
      _ = 1 := mul_inv_cancel₀ hM₃.ne'
  have hpl : ∀ {z : ℂ}, z ∈ verticalStripClosed σ₁ σ₂ → ‖G z‖ ≤ 1 := fun hz ↦
    phragmen_lindelof_vertical_strip_of_exp_le hG_diffCont hA_nn
      (by positivity : (0 : ℝ) < Real.pi / (σ₂ - σ₁)) hG_strip_bd hline₁ hline₂ hz
  let r : ℝ := ‖w - z₀‖
  have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hw₁
  let s₀ : ℂ := (Real.log r : ℂ) + ((w - z₀).arg : ℂ) * I
  have hs₀_mem : s₀ ∈ verticalStripClosed σ₁ σ₂ := by
    refine ⟨?_, ?_⟩
    · simp only [s₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_le_log hr₁ hw₁
    · simp only [s₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_le_log hr_pos hw₃
  have hexp_s₀ : z₀ + Complex.exp s₀ = w := by
    have hcexp : Complex.exp s₀ = (r : ℂ) * Complex.exp (((w - z₀).arg : ℂ) * I) := by
      rw [show s₀ = (Real.log r : ℂ) + ((w - z₀).arg : ℂ) * I from rfl, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hr_pos]
    rw [hcexp, Complex.norm_mul_exp_arg_mul_I (w - z₀)]
    ring
  have hGs₀ : ‖G s₀‖ ≤ 1 := hpl hs₀_mem
  have hs₀_re : s₀.re = Real.log r := by simp [s₀]
  have hG_eq : ‖G s₀‖ = ‖h w‖ * Real.exp (-(k * Real.log r + b)) := by
    dsimp only [G]
    rw [hexp_s₀, norm_mul, Complex.norm_exp]
    have hre : (-((k : ℂ) * s₀ + (b : ℂ))).re = -(k * Real.log r + b) := by
      simp [hs₀_re]
    rw [hre]
  have hnorm_hw : ‖h w‖ ≤ Real.exp (k * Real.log r + b) := by
    rw [hG_eq, Real.exp_neg, ← div_eq_mul_inv] at hGs₀
    have hexp_pos : 0 < Real.exp (k * Real.log r + b) := Real.exp_pos _
    exact (div_le_one hexp_pos).mp hGs₀
  have hlin_eq : k * Real.log r + b = (1 - θ) * Real.log M₁ + θ * Real.log M₃ := by
    have hθ_eq : θ = (Real.log r - σ₁) / (σ₂ - σ₁) := by
      dsimp only [θ, σ₁, σ₂, r]
      rw [Real.log_div hr_pos.ne' hr₁.ne', Real.log_div (lt_trans hr₁ hr₁₃).ne' hr₁.ne']
    rw [hθ_eq]
    dsimp only [k, b]
    field_simp [hden_pos.ne']
    ring
  rw [hlin_eq, Real.exp_add, mul_comm (1 - θ) (Real.log M₁), mul_comm θ (Real.log M₃),
    ← Real.rpow_def_of_pos hM₁, ← Real.rpow_def_of_pos hM₃] at hnorm_hw
  exact hnorm_hw

/-- A bound at each of two radii controls the entire intermediate closed
disk by logarithmic interpolation of the boundary maxima. -/
theorem norm_le_three_circles_closedBall {h : ℂ → ℂ} {z₀ : ℂ} {r₁ q r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hrq : r₁ ≤ q) (hqr : q ≤ r₃) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃) (hh : DifferentiableOn ℂ h (Metric.ball z₀ R))
    (h₁ : ∀ w ∈ Metric.sphere z₀ r₁, ‖h w‖ ≤ M₁) (h₃ : ∀ w ∈ Metric.sphere z₀ r₃, ‖h w‖ ≤ M₃)
    {w : ℂ} (hw : w ∈ Metric.closedBall z₀ q) :
    let θ := Real.log (q / r₁) / Real.log (r₃ / r₁)
    ‖h w‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hh.diffContOnCl_ball (Metric.closedBall_subset_ball (hqr.trans_lt hr₃R))) _ (closure_ball z₀ (hr₁.trans_le hrq).ne' ▸ hw)
  intro v hv
  have he := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hv)
  rw [dist_eq_norm] at he
  simpa [he] using norm_le_three_circles_annulus hr₁ hr₁₃ hr₃R hM₁ hM₃ hh h₁ h₃
    (w := v) (he ▸ hrq) (he ▸ hqr)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
