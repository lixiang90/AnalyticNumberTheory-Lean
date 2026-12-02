module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A sharp first-order binomial remainder for complex exponents -/

public section

noncomputable section

open Complex Set MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

private theorem re_one_add_scaled_ge {s : ℂ} (hs : ‖s‖ ≤ 1/2) {u : ℝ} (hu : u ∈ Icc 0 1) :
    1-u/2 ≤ (1+(u : ℂ)*s).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm s).trans hs)).1
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left h hu.1]

private theorem scaled_mem_slitPlane {s : ℂ} (hs : ‖s‖ ≤ 1/2) {u : ℝ} (hu : u ∈ Icc 0 1) :
    1+(u : ℂ)*s ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl ((by linarith [hu.2] : 0 < 1-u/2).trans_le (re_one_add_scaled_ge hs hu)))

/-- Along a radial segment of length at most 1/2, a power with |cs| ≤ 3 is
majorized by (1−u/2)⁻⁶. This estimate retains the dependence on the position u
needed when integrating the second derivative of the binomial. -/
theorem norm_cpow_scaled_le_inv_six {s c : ℂ} (hs : ‖s‖ ≤ 1/2) (hc : ‖c*s‖ ≤ 3)
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    ‖(1+(u : ℂ)*s)^c‖ ≤ ((1-u/2)^6)⁻¹ := by
  let z (y : ℝ) : ℂ := 1+(y : ℂ)*s
  let g (y : ℝ) := (Complex.log (z y)*c).re+6*Real.log (1-y/2)
  let dg (y : ℝ) := (s/z y*c).re-3/(1-y/2)
  have hD (y : ℝ) (hy : y ∈ Icc 0 1) : HasDerivAt g (dg y) y := by
    have h₀ : 0 < 1-y/2 := by linarith [hy.2]
    have hz : HasDerivAt (fun w : ℂ => 1+w*s) s (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const s).const_add 1
    have hcl := ((hz.clog (scaled_mem_slitPlane hs hy)).mul_const c).real_of_complex
    have hl := ((((hasDerivAt_id y).div_const 2).const_sub 1).log h₀.ne').const_mul 6
    exact (hcl.add hl).congr_deriv (by dsimp [dg,z]; ring)
  have hneg (y : ℝ) (hy : y ∈ Icc 0 1) : dg y ≤ 0 := by
    have h₀ : 0 < 1-y/2 := by linarith [hy.2]
    have hlow : 1-y/2 ≤ ‖z y‖ := (re_one_add_scaled_ge hs hy).trans (Complex.re_le_norm _)
    apply sub_nonpos.mpr
    apply (Complex.re_le_norm _).trans
    rw [show s/z y*c=c*s/z y by ring, norm_div]
    exact (div_le_div_of_nonneg_right hc (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) h₀ hlow)
  have hanti : AntitoneOn g (Icc (0:ℝ) 1) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hD y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => (hD y (interior_subset hy)).deriv.le.trans (hneg y (interior_subset hy)))
  have hv := hanti (left_mem_Icc.mpr zero_le_one) hu hu.1
  have hzero : g 0=0 := by simp [g,z]
  rw [hzero] at hv
  have hlog : (Complex.log (z u)*c).re ≤ -(6*Real.log (1-u/2)) := by
    dsimp only [g] at hv
    linarith only [hv]
  have hbase : 0 < 1-u/2 := by linarith [hu.2]
  change ‖(z u)^c‖ ≤ _
  rw [Complex.cpow_def_of_ne_zero (slitPlane_ne_zero (scaled_mem_slitPlane hs hu)), Complex.norm_exp]
  apply (Real.exp_le_exp.mpr hlog).trans_eq
  rw [Real.exp_neg, show (6:ℝ)*Real.log (1-u/2) = (6:ℕ)*Real.log (1-u/2) by norm_num,
    Real.exp_nat_mul, Real.exp_log hbase]

private theorem integral_binomial_majorant :
    (∫ y in (0 : ℝ)..1, (1-y)*((1-y/2)^6)⁻¹) = 13/5 := by
  let b (y : ℝ) := 1-y/2
  let A (y : ℝ) := (((b y)^4)⁻¹+(1-y)*2*((b y)^5)⁻¹)/5
  have hb (y : ℝ) : HasDerivAt b (-(1/2)) y := by
    simpa [b] using ((hasDerivAt_id y).div_const 2).const_sub 1
  have hpos (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0 < b y := by dsimp only [b]; linarith [hy.2]
  have hder (y : ℝ) (hy : y ∈ uIcc (0:ℝ) 1) :
      HasDerivAt A ((1-y)*((b y)^6)⁻¹) y := by
    rw [uIcc_of_le zero_le_one] at hy
    have hne := (hpos y hy).ne'
    have h₄ := ((hb y).pow 4).inv (pow_ne_zero _ hne)
    have h₅ := ((hb y).pow 5).inv (pow_ne_zero _ hne)
    have hfac := (((hasDerivAt_id y).const_sub 1).mul_const 2).mul h₅
    exact ((h₄.add hfac).div_const 5).congr_deriv (by
      simp only [Pi.pow_apply, Pi.inv_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat]
      field_simp [hne]
      ring)
  have hi : IntervalIntegrable (fun y => (1-y)*((b y)^6)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply (continuousOn_const.sub continuousOn_id).mul
    exact ((continuousOn_const.sub (continuousOn_id.div_const 2)).pow 6).inv₀
      (fun y hy => pow_ne_zero _ (hpos y hy).ne')
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  norm_num [A,b] at hh
  exact hh

/-- Sharp binomial remainder for principal complex powers. If |s| ≤ 1/2 and
|ms| ≤ 2, the error after the linear term is at most (13/5)|m|(|m|+1)|s|². -/
theorem norm_cpow_one_add_sub_linear_le {m s : ℂ} (hs : ‖s‖ ≤ 1/2) (hms : ‖m*s‖ ≤ 2) :
    ‖(1+s)^m-1-m*s‖ ≤ (13/5)*‖m‖*(‖m‖+1)*‖s‖^2 := by
  let z (y : ℝ) : ℂ := 1+(y : ℂ)*s
  let f (y : ℝ) := (z y)^m
  let df (y : ℝ) := m*(z y)^(m-1)*s
  let ddf (y : ℝ) := m*(m-1)*(z y)^(m-2)*s^2
  let C := ‖m‖*(‖m‖+1)*‖s‖^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpow (v : ℂ) (y : ℝ) (hy : y ∈ Icc 0 1) :
      HasDerivAt (fun x : ℝ => (z x)^v) (v*(z y)^(v-1)*s) y := by
    have hlin : HasDerivAt (fun w : ℂ => 1+w*s) s (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const s).const_add 1
    exact (hlin.cpow_const (c:=v) (scaled_mem_slitPlane hs hy)).comp_ofReal
  have hdf (y : ℝ) (hy : y ∈ Icc 0 1) : HasDerivAt df (ddf y) y := by
    apply (((hpow (m-1) y hy).const_mul m).mul_const s).congr_deriv
    dsimp only [ddf]
    rw [show m-1-1=m-2 by ring]
    ring
  have hsecond : ∀ y ∈ Icc (0:ℝ) 1, ‖ddf y‖ ≤ C*((1-y/2)^6)⁻¹ := by
    have h₁ : ‖m-1‖ ≤ ‖m‖+1 := by simpa using norm_sub_le m (1:ℂ)
    have h₂ : ‖(m-2)*s‖ ≤ 3 := by
      rw [sub_mul]
      have hh := norm_sub_le (m*s) (2*s)
      rw [norm_mul (2:ℂ) s, Complex.norm_ofNat] at hh
      linarith
    intro y hy
    have hm := norm_cpow_scaled_le_inv_six hs h₂ hy
    change ‖(z y)^(m-2)‖ ≤ _ at hm
    simp only [ddf, norm_mul, norm_pow]
    calc
      _ ≤ ‖m‖*(‖m‖+1)*((1-y/2)^6)⁻¹*‖s‖^2 := by gcongr
      _ = _ := by dsimp only [C]; ring
  let G (y : ℝ) := f y + (1-(y : ℂ))*df y
  let g (y : ℝ) := (1-(y : ℂ))*ddf y
  have hd (y : ℝ) (hy : y ∈ uIcc (0:ℝ) 1) : HasDerivAt G (g y) y := by
    rw [uIcc_of_le zero_le_one] at hy
    have hc : HasDerivAt (fun v : ℝ => 1-(v : ℂ)) (-1 : ℂ) y := by
      simpa using ((hasDerivAt_id (y : ℂ)).const_sub 1).comp_ofReal
    apply ((hpow m y hy).add (hc.mul (hdf y hy))).congr_deriv
    dsimp only [g,df]
    ring
  have hcddf : ContinuousOn ddf (Icc 0 1) := by
    apply ContinuousOn.mul _ continuousOn_const
    exact (continuousOn_const.mul (fun y hy => (hpow (m-2) y hy).continuousAt.continuousWithinAt))
  have hig : IntervalIntegrable g volume 0 1 :=
    ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul hcddf).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hig
  have hleft : G 1-G 0=(1+s)^m-1-m*s := by simp [G,f,df,z]; ring
  rw [hleft] at hFTC
  have hpos (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0 < 1-y/2 := by linarith [hy.2]
  have hmaj : IntervalIntegrable (fun y : ℝ => C*((1-y)*((1-y/2)^6)⁻¹)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul
    apply (continuousOn_const.sub continuousOn_id).mul
    exact ((continuousOn_const.sub (continuousOn_id.div_const 2)).pow 6).inv₀ (fun y hy => pow_ne_zero _ (hpos y hy).ne')
  rw [← hFTC]
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hmaj).trans_eq
  · rw [intervalIntegral.integral_const_mul, integral_binomial_majorant]
    dsimp only [C]
    ring
  · exact Filter.Eventually.of_forall fun y hy => by
      have hy' := Ioc_subset_Icc_self hy
      dsimp only [g]
      rw [norm_mul, show (1:ℂ)-(y:ℂ)=((1-y : ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2)]
      exact (mul_le_mul_of_nonneg_left (hsecond y hy') (sub_nonneg.mpr hy.2)).trans_eq (by ring)

/-- Equality is attained at m = −4 and s = −1/2. In particular the constant
13/5 in the uniform binomial remainder cannot be decreased. -/
theorem binomial_remainder_constant_optimal {C : ℝ}
    (h : ∀ {m s : ℂ}, ‖s‖ ≤ 1/2 → ‖m*s‖ ≤ 2 →
      ‖(1+s)^m-1-m*s‖ ≤ C*‖m‖*(‖m‖+1)*‖s‖^2) : 13/5 ≤ C := by
  have hh := h (m := -4) (s := -(1/2)) (by norm_num [norm_div]) (by norm_num [norm_mul, norm_div])
  rw [show (-(4:ℂ)) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast] at hh
  norm_num [norm_div] at hh
  linarith

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
