import AnalyticNumberTheory.DirichletSeries.PerronRectangle
import AnalyticNumberTheory.DirichletSeries.PerronResidueShift

/-! # The three sides of a finite Perron rectangle, including negative left edges -/

noncomputable section
open Complex Set MeasureTheory

namespace AnalyticNumberTheory.DirichletSeries

variable {l b T V H x : ℝ} {G F : ℂ → ℂ}

/-- Translate all three edges and pull the integrand back by the same amount. -/
theorem perronSideIntegral_translate (G : ℂ → ℂ) (l b T d : ℝ) :
    perronSideIntegral (fun s => G (s-d)) (l+d) (b+d) T = perronSideIntegral G l b T := by
  have h (y : ℝ) :
      (∫ u in (l+d)..(b+d), G ((u : ℂ)+y*I-d)) = ∫ u in l..b, G ((u : ℂ)+y*I) := by
    simp only [show ∀ u : ℝ, (u : ℂ)+y*I-d = ((u-d : ℝ) : ℂ)+y*I by
      intro u; rw [ofReal_sub]; ring]
    simpa only [add_sub_cancel_right] using
      intervalIntegral.integral_comp_sub_right (a := l+d) (b := b+d)
        (fun u : ℝ => G ((u : ℂ)+y*I)) d
  unfold perronSideIntegral
  rw [h T, h (-T)]
  simp only [ofReal_add, add_right_comm (l : ℂ) (d : ℂ), add_sub_cancel_right]

/-- The bound for a general integrand works on either side of zero.
It uses a square-root majorant on the left and a constant on the other
two edges. No regularity inside the rectangle is needed. -/
theorem norm_perronSideIntegral_le (hl : l ≠ 0) (hlb : l ≤ b) (hT : 0 < T)
    (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hc : ContinuousOn (fun t : ℝ => G ((l : ℂ)+t*I)) (Icc (-T) T))
    (hh : ∀ y : ℝ, |y| = T → ContinuousOn (fun u : ℝ => G ((u : ℂ)+y*I)) (Icc l b))
    (hv : ∀ t ∈ Icc (-T) T, ‖G ((l : ℂ)+t*I)‖ ≤ V / Real.sqrt (l^2+t^2))
    (hu : ∀ y : ℝ, |y| = T → ∀ u ∈ Icc l b, ‖G ((u : ℂ)+y*I)‖ ≤ H / T) :
    ‖perronSideIntegral G l b T‖ ≤
      Real.sqrt 2 / Real.pi * V * Real.log (1 + T/|l|) + (b-l)/(Real.pi*T)*H := by
  let d := |l| - l
  have hd : l+d = |l| := by dsimp [d]; ring
  let J := fun s : ℂ => G (s-d)
  have hj (u y : ℝ) : J ((u : ℂ)+y*I) = G (((u-d : ℝ) : ℂ)+y*I) := by
    unfold J
    rw [ofReal_sub u d, sub_add_eq_add_sub]
  have hleft (t : ℝ) : J (((l+d : ℝ) : ℂ)+t*I) = G ((l : ℂ)+t*I) := by
    rw [hj, add_sub_cancel_right]
  have hm : MapsTo (fun u => u-d) (Icc (l+d) (b+d)) (Icc l b) :=
    fun u hu => ⟨le_sub_iff_add_le.mpr hu.1, sub_le_iff_le_add.mpr hu.2⟩
  have hch (y : ℝ) (hy : |y| = T) :
      ContinuousOn (fun u : ℝ => J ((u : ℂ)+y*I)) (Icc (l+d) (b+d)) := by
    simp_rw [hj]
    exact (hh y hy).comp (continuous_id.sub continuous_const).continuousOn hm
  have hbh (y : ℝ) (hy : |y| = T) (u : ℝ) (hu' : u ∈ Icc (l+d) (b+d)) :
      ‖J ((u : ℂ)+y*I)‖ ≤ H * (1 : ℝ)^(b+d) / T := by
    rw [hj, Real.one_rpow, mul_one]
    exact hu y hy _ (hm hu')
  have htop := abs_of_pos hT
  have hbot : |-T| = T := by rw [abs_neg, htop]
  have h := norm_shifted_perron_sides_le (G := J) (x := 1) zero_lt_one
    (show 0 < l+d by rw [hd]; exact abs_pos.mpr hl) (add_le_add_left hlb d) hT hV hH
    (by simpa only [hleft] using hc) (hch T htop) (hch (-T) hbot)
    (fun t ht => by rw [hleft, Real.one_rpow, mul_one, hd, sq_abs]; exact hv t ht)
    (hbh T htop) (hbh (-T) hbot)
  rw [← perronSideIntegral_translate G l b T d]
  simp only [Real.one_rpow, mul_one, add_sub_add_right_eq_sub] at h
  rw [← hd]
  exact h

/-- The vertical and horizontal costs of moving a Perron integral to l.
The logarithm involves the distance of the new line from zero. -/
def perronSideBound (x l b T V H : ℝ) : ℝ :=
  Real.sqrt 2 / Real.pi * (V*x^l) * Real.log (1+T/|l|) + (b-l)/(Real.pi*T)*(H*x^b)

/-- A bound V for the continuation on the left edge and H on both
horizontal edges suffices even when the contour crosses the origin. -/
theorem norm_perronSideIntegral_of_bounds (hx : 1 ≤ x) (hl : l ≠ 0) (hlb : l ≤ b) (hT : 0 < T)
    (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hedge : ∀ z ∈ Icc l b ×ℂ Icc (-T) T, z.re=l ∨ z.re=b ∨ z.im = -T ∨ z.im=T → AnalyticAt ℂ F z)
    (hv : ∀ t ∈ Icc (-T) T, ‖F ((l : ℂ)+t*I)‖ ≤ V)
    (hu : ∀ y : ℝ, |y| = T → ∀ u ∈ Icc l b, ‖F ((u : ℂ)+y*I)‖ ≤ H) :
    ‖perronSideIntegral (perronIntegrand F x) l b T‖ ≤ perronSideBound x l b T V H := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply norm_perronSideIntegral_le hl hlb hT (show 0 ≤ V*x^l by positivity)
    (show 0 ≤ H*x^b by positivity)
  · intro t ht
    have hF := hedge ((l : ℂ)+t*I) (by simpa [mem_reProdIm, hlb] using ht) (.inl (by simp))
    have hn : (l : ℂ)+t*I ≠ 0 := fun h => hl (by simpa using congrArg Complex.re h)
    exact ((analyticAt_perronIntegrand hx₀ hF hn).continuousAt.comp
      (f := fun v : ℝ => (l : ℂ)+v*I) (by fun_prop)).continuousWithinAt
  · intro y hy u hu'
    have hym := abs_le.mp hy.le
    have hF := hedge ((u : ℂ)+y*I) (by simpa [mem_reProdIm] using And.intro hu' hym)
      (.inr (.inr (by
        rcases le_total 0 y with h|h
        · right; simpa [abs_of_nonneg h] using hy
        · left; simpa [abs_of_nonpos h, neg_eq_iff_eq_neg] using hy)))
    have hn : (u : ℂ)+y*I ≠ 0 := by
      intro h
      have he : y = 0 := by simpa using congrArg Complex.im h
      simp [he, hT.ne] at hy
    exact ((analyticAt_perronIntegrand hx₀ hF hn).continuousAt.comp
      (f := fun v : ℝ => (v : ℂ)+y*I) (by fun_prop)).continuousWithinAt
  · intro t ht
    have hz : ‖(l : ℂ)+t*I‖ = Real.sqrt (l^2+t^2) := by
      rw [norm_def, normSq_apply]
      simp [pow_two]
    rw [perronIntegrand, norm_div, norm_mul, hz, norm_cpow_eq_rpow_re_of_pos hx₀,
      show ((l : ℂ)+t*I).re = l by simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht) (by positivity))
      (Real.sqrt_nonneg _)
  · intro y hy u hu'
    have hz : T ≤ ‖(u : ℂ)+y*I‖ := by
      simpa [hy] using abs_im_le_norm ((u : ℂ)+y*I)
    rw [perronIntegrand, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx₀,
      show ((u : ℂ)+y*I).re = u by simp]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (hu y hy u hu') (Real.rpow_le_rpow_of_exponent_le hx hu'.2) (by positivity) hH)
      hT hz

end AnalyticNumberTheory.DirichletSeries
