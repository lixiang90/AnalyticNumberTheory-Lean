import AnalyticNumberTheory.DirichletSeries.RieszKernelBounds

/-! # The quartic Riesz kernel near the boundary of its first strip -/

noncomputable section
open Complex Real
namespace AnalyticNumberTheory.DirichletSeries

/-- The four factors left after removing the pole at zero from the quartic Riesz kernel. -/
def quarticRieszTail {R : Type*} [Semiring R] (w : R) : R :=
  (w+1)*(w+2)*(w+3)*(w+4)

/-- Factorization of the fourth Riesz denominator at its first pole. -/
theorem rieszDenom_four_eq (w : ℂ) : rieszDenom 4 w = w*quarticRieszTail w := by
  norm_num [rieszDenom,Finset.prod_range_succ,quarticRieszTail] <;> ring

/-- At a nonnegative real argument the four trailing factors have product at least 4!. -/
theorem quarticRieszTail_ge_factorial {p : ℝ} (hp : 0≤p) : 24≤quarticRieszTail p := by
  unfold quarticRieszTail
  calc (24:ℝ) = (1*2*3*4:ℝ) := by norm_num
       _ ≤ _ := by gcongr <;> linarith

private theorem quarticRieszTail_ne_zero_aux {z : ℂ} (hz : -1<z.re) (k : ℝ) (hk : 1≤k) :
    z+(k:ℂ)≠0 := by
  intro h
  have H := congrArg Complex.re h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at H
  linarith

/-- The trailing polynomial has no zero in the open half-plane Re w > −1. -/
theorem quarticRieszTail_ne_zero {z : ℂ} (hz : -1<z.re) : quarticRieszTail z≠0 := by
  have H := quarticRieszTail_ne_zero_aux hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simpa using H 1 le_rfl)
    (by simpa using H 2 (by norm_num))) (by simpa using H 3 (by norm_num))) (by simpa using H 4 (by norm_num))

/-- Above height one the quartic denominator absorbs cubic growth and leaves a quadratic integrable tail, uniformly in the real part. -/
theorem quartic_riesz_high_factor_bound {w : ℂ} (hu : 1≤|w.im|) :
    (|w.im|+2)^3*(1+w.im^2)≤54*‖rieszDenom 4 w‖ := by
  let t := w.im
  have hn := im_pow_le_rieszDenom_norm 4 w
  have h3 : (|t|+2)^3≤(3*|t|)^3 := by gcongr <;> dsimp [t] <;> linarith
  have h2 : 1+t^2≤2*|t|^2 := by nlinarith only [sq_abs t,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hu]
  calc _ ≤ (3*|t|)^3*(2*|t|^2) := mul_le_mul h3 h2 (by positivity) (by positivity)
       _ = 54*|w.im|^5 := by dsimp only [t]; ring
       _ ≤ _ := by gcongr

/-- On Re w = −β the only loss in the quartic denominator as β tends to one is a single factor 1−β. -/
theorem quartic_riesz_left_factor_bound {β : ℝ} (hβ : 1/2≤β) (hβ' : β<1) (t : ℝ) :
    (1-β)*((|t|+2)^3*(1+t^2)) ≤ 108*‖rieszDenom 4 ((-β:ℝ)+t*I)‖ := by
  let w : ℂ := ((-β:ℝ):ℂ)+(t:ℂ)*I
  have hre : w.re = -β := by simp [w]
  have him : w.im = t := by simp [w]
  have hp : 0<1-β := sub_pos.mpr hβ'
  by_cases ht : |t|≤1
  · have hn₀ : (1/2:ℝ)≤‖w‖ := by
      have hh := Complex.abs_re_le_norm w
      rw [hre,abs_neg,abs_of_nonneg (by linarith only [hβ] : 0≤β)] at hh
      exact hβ.trans hh
    have hn (k : ℝ) : k-β≤‖w+(k:ℂ)‖ := by
      simpa only [add_re,ofReal_re,hre,sub_eq_add_neg,add_comm] using Complex.re_le_norm (w+(k:ℂ))
    have hn₁ : 1-β≤‖w+1‖ := by simpa using hn 1
    have hn₂ : 1≤‖w+2‖ := by
      have H : 2-β≤‖w+2‖ := by simpa using hn 2
      linarith
    have hn₃ : 1≤‖w+3‖ := by
      have H : 3-β≤‖w+3‖ := by simpa using hn 3
      linarith
    have hn₄ : 1≤‖w+4‖ := by
      have H : 4-β≤‖w+4‖ := by simpa using hn 4
      linarith
    have hnorm : (1/2)*(1-β)≤‖rieszDenom 4 w‖ := by
      rw [rieszDenom_four_eq,quarticRieszTail]
      simp only [norm_mul]
      calc (1/2)*(1-β) = (1/2)*((1-β)*1*1*1) := by ring
           _ ≤ _ := by gcongr
    have h3 : (|t|+2)^3≤(3:ℝ)^3 := by gcongr <;> linarith
    have h2 : t^2≤1 := by nlinarith only [sq_abs t,mul_self_le_mul_self (abs_nonneg t) ht]
    have h54 : (|t|+2)^3*(1+t^2)≤54 := by
      calc _ ≤ (3:ℝ)^3*2 := mul_le_mul h3 (by linarith) (by positivity) (by norm_num)
           _ = _ := by norm_num
    change _ ≤ 108*‖rieszDenom 4 w‖
    nlinarith only [mul_le_mul_of_nonneg_left h54 hp.le,hnorm]
  · have hu : 1≤|t| := (lt_of_not_ge ht).le
    have h54 := quartic_riesz_high_factor_bound (w:=w) (him ▸ hu)
    rw [him] at h54
    change _ ≤ 108*‖rieszDenom 4 w‖
    calc _ ≤ 1*((|t|+2)^3*(1+t^2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ ≤ 54*‖rieszDenom 4 w‖ := by simpa using h54
         _ ≤ _ := by linarith only [norm_nonneg (rieszDenom 4 w)]

end AnalyticNumberTheory.DirichletSeries
