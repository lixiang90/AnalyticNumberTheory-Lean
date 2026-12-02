import AnalyticNumberTheory.AnalyticTools.LinearPoleSlope
import AnalyticNumberTheory.PrimeDistribution.LinearExplicitFormula
import AnalyticNumberTheory.RiemannZeta.TrivialZeroBounds

/-! # Signed linear averages of the Chebyshev function

Forward and backward additive averages bracket the inclusive count even at a prime power.
The pole contributes x+h/2. The constant and all trivial zeros together contribute
less than 5/2 in norm when the segment stays above 3/2.
-/

noncomputable section

open Complex Set MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- The average of ψ along the oriented segment from x to x+h, parametrized by [0,1]. -/
def linearMangoldtSlope (x h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Chebyshev.psi (x+h*t)

/-- The backward and forward linear averages bracket the inclusive value of ψ at x,
including at a prime power. A step of zero is allowed. -/
theorem linearMangoldtSlope_brackets (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    linearMangoldtSlope x (-h) ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ linearMangoldtSlope x h := by
  have hM : Monotone (fun t : ℝ => Chebyshev.psi (x+h*t)) := fun _ _ hab =>
    Chebyshev.psi_mono (add_le_add_right (mul_le_mul_of_nonneg_left hab hh) x)
  have hA : Antitone (fun t : ℝ => Chebyshev.psi (x+(-h)*t)) := fun _ _ hab =>
    Chebyshev.psi_mono (add_le_add_right (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hh)) x)
  have hC : (∫ _t in (0 : ℝ)..1, Chebyshev.psi x) = Chebyshev.psi x := by simp
  constructor
  · rw [← hC]
    exact intervalIntegral.integral_mono_on zero_le_one hA.intervalIntegrable intervalIntegrable_const
      (fun t ht => Chebyshev.psi_mono (by nlinarith only [mul_nonneg hh ht.1]))
  · rw [← hC]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hM.intervalIntegrable
      (fun t ht => Chebyshev.psi_mono (le_add_of_nonneg_right (mul_nonneg hh ht.1)))

/-- The oriented average is the ordinary difference quotient of the first linear
von Mangoldt mean, for either sign of the nonzero step. -/
theorem ofReal_linearMangoldtSlope_eq_difference {x h : ℝ} (hx : 1 ≤ x) (hxh : 1 ≤ x+h) (hh : h ≠ 0) :
    (linearMangoldtSlope x h : ℂ) =
      (linearWeightedSum (fun n => (Λ n : ℂ)) (x+h)-linearWeightedSum (fun n => (Λ n : ℂ)) x)/(h : ℂ) := by
  have H := intervalIntegral.integral_add_adjacent_intervals (f := Chebyshev.psi) (μ := volume)
    (a := (1 : ℝ)) (b := x) (c := x+h) Chebyshev.psi_mono.intervalIntegrable Chebyshev.psi_mono.intervalIntegrable
  rw [linearWeightedSum_vonMangoldt_eq_integral_psi hxh, linearWeightedSum_vonMangoldt_eq_integral_psi hx,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, ← H, linearMangoldtSlope,
    intervalIntegral.integral_comp_add_mul Chebyshev.psi hh x]
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add]
  ring

/-- The signed additive explicit formula. The nontrivial zeros are counted with their
analytic multiplicities, and both series converge absolutely. -/
theorem linearMangoldtSlope_explicit_formula (Z : ZetaZeroEnumeration) {x h : ℝ}
    (hx : 1 ≤ x) (hxh : 1 ≤ x+h) (hh : h ≠ 0) :
    (linearMangoldtSlope x h : ℂ) = (x : ℂ)+(h : ℂ)/2 - Complex.log (2*(Real.pi : ℂ)) -
      (∑' n, linearPoleSlope (Z.zero n) x h) - ∑' n, linearPoleSlope (trivialZetaZero n) x h := by
  obtain ⟨hN₀,hT₀⟩ := summable_norm_linearPoleWeight_zeta Z hx
  obtain ⟨hN₁,hT₁⟩ := summable_norm_linearPoleWeight_zeta Z hxh
  rw [ofReal_linearMangoldtSlope_eq_difference hx hxh hh, linearWeightedSum_vonMangoldt_explicit_formula Z hx,
    linearWeightedSum_vonMangoldt_explicit_formula Z hxh,
    (hasSum_linearPoleSlope hN₀.of_norm hN₁.of_norm).tsum_eq, (hasSum_linearPoleSlope hT₀.of_norm hT₁.of_norm).tsum_eq,
    Complex.ofReal_add]
  field_simp [Complex.ofReal_ne_zero.mpr hh]
  ring

private theorem norm_trivial_residue_le (n : ℕ) {v : ℝ} (hv : (3 : ℝ)/2 ≤ v) :
    ‖(v : ℂ)^(trivialZetaZero n)/trivialZetaZero n‖ ≤ (1/2 : ℝ)^(n+1)/2 := by
  have hv₀ : 0 < v := by linarith
  have hN : 2 ≤ ‖trivialZetaZero n‖ := by
    have H := Complex.abs_re_le_norm (trivialZetaZero n)
    rw [re_trivialZetaZero, abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])] at H
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hv₀, re_trivialZetaZero]
  apply div_le_div₀ (by positivity) _ (by norm_num) hN
  rw [show -2*((n:ℝ)+1) = (-2:ℝ)*(↑(n+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul hv₀.le, Real.rpow_natCast, Real.rpow_neg hv₀.le, Real.rpow_two]
  gcongr
  rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hv₀) (by norm_num)]
  nlinarith [sq_nonneg (v-3/2)]

/-- On segments with both endpoints at least 3/2, the entire contribution of the
trivial zeros to a signed average has norm at most 1/2. -/
theorem norm_tsum_linearPoleSlope_trivial_le {x h : ℝ} (hx : 3/2 ≤ x) (hxh : 3/2 ≤ x+h) (hh : h ≠ 0) :
    ‖∑' n, linearPoleSlope (trivialZetaZero n) x h‖ ≤ 1/2 := by
  have hseg (t : ℝ) (ht : t ∈ Icc 0 1) : 3/2 ≤ x+h*t := by
    have H := add_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ht.2))
      (mul_nonneg (sub_nonneg.mpr hxh) ht.1)
    linarith only [H]
  have hg := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)).div_const 2
  apply (tsum_of_norm_bounded hg ?_).trans_eq (by norm_num)
  intro n
  have hn : trivialZetaZero n ≠ -1 := by
    intro e
    have hr := re_trivialZetaZero n
    rw [e] at hr
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [linearPoleSlope_eq_integral (trivialZetaZero_ne_zero n) hn (by linarith) (by linarith) hh]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => ((x+h*t : ℝ) : ℂ)^(trivialZetaZero n)/trivialZetaZero n)
    (C := (1/2 : ℝ)^(n+1)/2) (fun t ht => norm_trivial_residue_le n
      (hseg t (Ioc_subset_Icc_self ((uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)) ▸ ht))))).trans_eq
  simp [pow_succ]

/-- Removing the pole at one and all nontrivial-zero slopes leaves a remainder
strictly smaller than 5/2, uniformly on every segment above 3/2. -/
theorem norm_linearMangoldtSlope_remainder_lt (Z : ZetaZeroEnumeration) {x h : ℝ}
    (hx : 3/2 ≤ x) (hxh : 3/2 ≤ x+h) (hh : h ≠ 0) :
    ‖(linearMangoldtSlope x h : ℂ)-((x : ℂ)+(h : ℂ)/2-(∑' n, linearPoleSlope (Z.zero n) x h))‖ < 5/2 := by
  let C := Complex.log (2*(Real.pi : ℂ))
  have hC : ‖C‖ < 2 := by
    have hπ : 0 < 2*Real.pi := by positivity
    have h₁ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    rw [show C = (Real.log (2*Real.pi) : ℂ) by rw [Complex.ofReal_log hπ.le]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₁)]
    apply (Real.log_lt_iff_lt_exp hπ).mpr
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9, sq_nonneg (Real.exp 1-27/10)]
  rw [linearMangoldtSlope_explicit_formula Z (by linarith) (by linarith) hh]
  have he : ∀ a b d : ℂ, a-C-b-d-(a-b) = -(C+d) := by intros; ring
  rw [he, norm_neg]
  exact (norm_add_le C _).trans_lt (by linarith [norm_tsum_linearPoleSlope_trivial_le hx hxh hh])

end AnalyticNumberTheory.PrimeDistribution
