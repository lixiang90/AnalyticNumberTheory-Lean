import AnalyticNumberTheory.DirichletSeries.LogarithmicCutoffDifferences
import AnalyticNumberTheory.DirichletSeries.LogPerronContours

/-! # Vertical weights for a sharp Perron difference -/

noncomputable section
open Complex Real MeasureTheory
namespace AnalyticNumberTheory.DirichletSeries

/-- The integrable weight for recovering a sharp cutoff. The transition
occurs at distance H from the origin on the vertical line. -/
def sharpPerronWeight (σ H t : ℝ) : ℝ :=
  min ‖(σ : ℂ)+t*I‖⁻¹ (H/‖(σ : ℂ)+t*I‖^2)

/-- A nonnegative transition height gives a nonnegative integration weight. -/
theorem sharpPerronWeight_nonneg {H : ℝ} (hH : 0 ≤ H) (σ t : ℝ) : 0 ≤ sharpPerronWeight σ H t :=
  le_min (by positivity) (by positivity)

/-- Increasing the transition height gives a common majorant for smaller cutoffs. -/
theorem sharpPerronWeight_mono (σ t : ℝ) {H K : ℝ} (h : H ≤ K) :
    sharpPerronWeight σ H t ≤ sharpPerronWeight σ K t :=
  min_le_min_left _ (div_le_div_of_nonneg_right h (sq_nonneg _))

/-- The two height bounds meet continuously on any positive vertical line. -/
theorem continuous_sharpPerronWeight {σ : ℝ} (hσ : 0 < σ) (H : ℝ) :
    Continuous (sharpPerronWeight σ H) := by
  have hc : Continuous (fun t : ℝ => ‖(σ : ℂ)+t*I‖) := by fun_prop
  have hn (t : ℝ) : ‖(σ : ℂ)+t*I‖ ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    hσ.ne' (by simpa using congrArg Complex.re h)
  exact (hc.inv₀ hn).min (continuous_const.div (hc.pow 2) fun t => pow_ne_zero 2 (hn t))

private theorem exp_increment {s : ℂ} {r : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2) (hs : s.re ≤ 1) :
    ‖Complex.exp (s*(Real.log r : ℝ))-1‖ ≤ 3*(‖s‖*Real.log r) ∧
    ‖Complex.exp (s*(Real.log r : ℝ))-1‖ ≤ 3 := by
  let z := s*(Real.log r : ℝ)
  have hl := Real.log_pos hr
  have hnorm : ‖z‖ = ‖s‖*Real.log r := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl.le]
  have hb : ‖Complex.exp z-1‖ ≤ 3 := by
    have he : ‖Complex.exp z‖ ≤ r := by
      rw [Complex.norm_exp, ← Real.exp_log (zero_lt_one.trans hr)]
      apply Real.exp_le_exp.mpr
      change (s*(Real.log r : ℝ)).re ≤ _
      simpa using mul_le_mul_of_nonneg_right hs hl.le
    exact (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  refine ⟨?_,hb⟩
  change ‖Complex.exp z-1‖ ≤ _
  rw [← hnorm]
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le hz).trans (by linarith [norm_nonneg z])
  · linarith

/-- On every line 0 < σ ≤ 1 the normalized half-step gains one power
of |s| near the origin and retains quadratic decay at large heights.
The bound is uniform in the numerator F. -/
theorem norm_logPerronTrace_half_step_le (F : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖(logPerronTrace F σ (N+1/2) t-logPerronTrace F σ N t) /
      (Real.log (1+1/(2*(N : ℝ))) : ℂ)‖ ≤
      3*(N : ℝ)^σ*‖F ((σ : ℂ)+t*I)‖*sharpPerronWeight σ (2*N+1) t := by
  let s := (σ : ℂ)+t*I
  let r := 1+1/(2*(N : ℝ))
  let l := Real.log r
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp₁ : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr₂ : r ≤ 2 := by
    dsimp only [r]; have hle : 1/(2*(N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hl : 0 < l := Real.log_pos hr
  have hs : s.re = σ := by simp [s]
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr fun h => hσ.ne' (hs.symm.trans (by rw [h]; rfl))
  have hlog : Real.log ((N : ℝ)+1/2) = Real.log N + l := by
    rw [show (N : ℝ)+1/2 = N*r by dsimp only [r]; field_simp,
      Real.log_mul hp.ne' (zero_lt_one.trans hr).ne']
  have hdiff : (logPerronTrace F σ (N+1/2) t-logPerronTrace F σ N t)/(l : ℂ) =
      F s * Complex.exp (s*(Real.log N : ℝ)) * (Complex.exp (s*(l : ℂ))-1)/(s^2*(l : ℂ)) := by
    simp only [logPerronTrace,logPerronKernel,hlog,Complex.ofReal_add,mul_add,Complex.exp_add]
    dsimp only [s]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have he : ‖Complex.exp (s*(Real.log N : ℝ))‖ = (N : ℝ)^σ := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos hp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hs,mul_comm]
  obtain ⟨hshort,hlong⟩ := exp_increment (s := s) hr hr₂ (hs ▸ hσ')
  have hi := inv_log_half_step_le hN
  change l⁻¹ ≤ 2*(N : ℝ)+1 at hi
  rw [show (Real.log (1+1/(2*(N : ℝ))) : ℂ) = (l : ℂ) by rfl, hdiff, norm_div,
    norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hl.le,he]
  let c := (N : ℝ)^σ*‖F s‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change ‖F s‖*(N : ℝ)^σ*‖Complex.exp (s*(l : ℂ))-1‖/(‖s‖^2*l) ≤
    3*(N : ℝ)^σ*‖F s‖*min ‖s‖⁻¹ ((2*(N : ℝ)+1)/‖s‖^2)
  rw [show ‖F s‖*(N : ℝ)^σ=c by dsimp only [c];ring,
    show 3*(N : ℝ)^σ*‖F s‖ = 3*c by dsimp only [c];ring,
    mul_min_of_nonneg _ _ (by positivity : 0≤3*c)]
  apply le_min
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hshort hc) (by positivity)).trans_eq
    change c*(3*(‖s‖*l))/(‖s‖^2*l) = _
    field_simp
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlong hc) (by positivity)).trans
    calc c*3/(‖s‖^2*l) = (3*c/‖s‖^2)*l⁻¹ := by ring
         _ ≤ (3*c/‖s‖^2)*(2*(N : ℝ)+1) := mul_le_mul_of_nonneg_left hi (by positivity)
         _ = _ := by ring

end AnalyticNumberTheory.DirichletSeries
