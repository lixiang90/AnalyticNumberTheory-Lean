import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BoundaryLogDerivative
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogPoleExpansion

/-! # Products with prescribed imaginary-axis zeros and one exterior pole -/

noncomputable section

open Complex Finset Set Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- The product with zeros at iγ, divided by a power of z+1 to control its
size on the imaginary axis. The finite index set retains multiplicities. -/
def regularizedPoleProduct {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (∏ n ∈ S, (z-(γ n : ℂ)*I))/(z+1)^m

private theorem norm_add_one_ge {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖z+1‖ := by
  have h := Complex.re_le_norm (z+1)
  simp only [Complex.add_re, Complex.one_re] at h
  linarith

private theorem add_one_ne {z : ℂ} (hz : 0 ≤ z.re) : z+1 ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (norm_add_one_ge hz))

/-- The product is holomorphic at every point of the closed right half-plane. -/
theorem differentiableAt_regularizedPoleProduct {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ (regularizedPoleProduct S γ m) z := by
  change DifferentiableAt ℂ (fun w : ℂ => (∏ n ∈ S, (w-(γ n : ℂ)*I))/(w+1)^m) z
  exact (show DifferentiableAt ℂ (fun w : ℂ => ∏ n ∈ S, (w-(γ n : ℂ)*I)) z by fun_prop).div
    (by fun_prop) (pow_ne_zero _ (add_one_ne hz))

/-- The modulus separates into the ordinary product of distances divided by a power. -/
theorem norm_regularizedPoleProduct {ι : Type*} (S : Finset ι) (γ : ι → ℝ) (m : ℕ) (z : ℂ) :
    ‖regularizedPoleProduct S γ m z‖ = (∏ n ∈ S, ‖z-(γ n : ℂ)*I‖)/‖z+1‖^m := by
  simp only [regularizedPoleProduct, norm_div, norm_prod, norm_pow]

/-- A right-half-plane bound retaining the excess degree in the denominator. -/
theorem norm_regularizedPoleProduct_le {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hγ : ∀ n ∈ S, |γ n| ≤ A) (k : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖regularizedPoleProduct S γ (S.card+k) z‖ ≤ (2+A)^S.card/‖z+1‖^k := by
  let D := ‖z+1‖
  have hD : 1 ≤ D := norm_add_one_ge hz
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hterm (n : ι) (hn : n ∈ S) : ‖z-(γ n : ℂ)*I‖ ≤ (2+A)*D := by
    have h₁ := norm_sub_le (z+1) (1+(γ n : ℂ)*I)
    rw [show z+1-(1+(γ n : ℂ)*I) = z-(γ n : ℂ)*I by ring] at h₁
    have h₂ := norm_add_le (1:ℂ) ((γ n : ℂ)*I)
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one] at h₂
    change ‖z-(γ n : ℂ)*I‖ ≤ D+‖1+(γ n : ℂ)*I‖ at h₁
    nlinarith only [h₁, h₂, hγ n hn, hD, mul_le_mul_of_nonneg_left hD hA]
  have hprod := Finset.prod_le_prod₀ (fun n (_ : n ∈ S) => norm_nonneg (z-(γ n : ℂ)*I)) hterm
  simp only [Finset.prod_const, mul_pow] at hprod
  rw [norm_regularizedPoleProduct]
  change (∏ n ∈ S, ‖z-(γ n : ℂ)*I‖)/D^(S.card+k) ≤ (2+A)^S.card/D^k
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  exact (mul_le_mul_of_nonneg_right hprod (pow_nonneg hD₀.le k)).trans_eq (by ring)

/-- At a global maximum of the regularized product on the imaginary
axis, the sum of simple fractions is at most 3m throughout the open inward ray. -/
theorem norm_poleSum_le_at_boundary_max {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    (m : ℕ) {t B : ℝ}
    (hglob : ∀ z : ℂ, 0 ≤ z.re → ‖regularizedPoleProduct S γ m z‖ ≤ B)
    (hmax : ∀ v : ℝ, ‖regularizedPoleProduct S γ m ((v : ℂ)*I)‖ ≤
      ‖regularizedPoleProduct S γ m ((t : ℂ)*I)‖)
    {x : ℝ} (hx : 0 < x) :
    ‖∑ n ∈ S, 1/((x : ℂ)+(t : ℂ)*I-(γ n : ℂ)*I)‖ ≤ 3*(m : ℝ) := by
  let F := regularizedPoleProduct S γ m
  let p (v : ℝ) : ℂ := (v : ℂ)+(t : ℂ)*I
  let a : ℂ := (t : ℂ)*I
  have hreg (z : ℂ) (hz : 0 ≤ z.re) : DifferentiableAt ℂ F z :=
    differentiableAt_regularizedPoleProduct S γ m hz
  have hcont : DiffContOnCl ℂ F {z : ℂ | 0 < z.re} := by
    constructor
    · exact fun z hz => (hreg z hz.le).differentiableWithinAt
    · rw [Complex.closure_setOfPred_lt_re]
      exact fun z hz => (hreg z hz).continuousAt.continuousWithinAt
  have hnon (z : ℂ) (hz : 0 < z.re) (n : ι) : z-(γ n : ℂ)*I ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    exact hz.ne' h
  have hF (z : ℂ) (hz : 0 < z.re) : F z ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun n _ => hnon z hz n)) (pow_ne_zero _ (add_one_ne hz.le))
  have hsup (z : ℂ) (hz : 0 < z.re) : ‖F z‖ ≤ ‖F a‖ :=
    norm_le_of_bounded_right_half_plane hcont hglob hmax hz.le
  have hl (v : ℝ) (hv : 0 < v) : ‖F a‖ ≤ Real.exp ((m : ℝ)*v)*‖F (p v)‖ := by
    have hnum : (∏ n ∈ S, ‖a-(γ n : ℂ)*I‖) ≤ ∏ n ∈ S, ‖p v-(γ n : ℂ)*I‖ := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro n _
      apply norm_le_norm_of_re_le_on_horizontal <;> simp [a, p, hv.le]
    have ha : 1 ≤ ‖a+1‖ := norm_add_one_ge (by simp [a])
    have hv' : 1 ≤ ‖p v+1‖ := norm_add_one_ge (by simpa [p] using hv.le)
    have hd : ‖p v+1‖ ≤ Real.exp v*‖a+1‖ := by
      have htri := norm_add_le (v : ℂ) (a+1)
      rw [← add_assoc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv] at htri
      change ‖p v+1‖ ≤ v+‖a+1‖ at htri
      exact htri.trans (by nlinarith only [mul_le_mul_of_nonneg_left ha hv.le,
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (norm_nonneg (a+1))])
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hd m
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    change ‖regularizedPoleProduct S γ m a‖ ≤ _*‖regularizedPoleProduct S γ m (p v)‖
    rw [norm_regularizedPoleProduct, norm_regularizedPoleProduct, ← mul_div_assoc,
      div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le ha) _) (pow_pos (zero_lt_one.trans_le hv') _)]
    exact (mul_le_mul hnum hpow (by positivity) (by positivity)).trans_eq (by ring)
  have hder := norm_logDeriv_le_of_inward_modulus hcont.differentiableOn hF hsup hl hx
  have hz : 0 < (p x).re := by simpa [p] using hx
  have hidentity : logDeriv F (p x) = (∑ n ∈ S, 1/(p x-(γ n : ℂ)*I))-(m : ℂ)/(p x+1) := by
    change logDeriv ((fun z : ℂ => ∏ n ∈ S, (z-(γ n : ℂ)*I))/(fun z : ℂ => (z+1)^m)) _ = _
    rw [logDeriv_div (f := fun z : ℂ => ∏ n ∈ S, (z-(γ n : ℂ)*I))
      (g := fun z : ℂ => (z+1)^m) (p x) (Finset.prod_ne_zero_iff.mpr (fun n _ => hnon _ hz n))
      (pow_ne_zero _ (add_one_ne hz.le)) (by fun_prop) (by fun_prop),
      logDeriv_fun_prod (f := fun n (z : ℂ) => z-(γ n : ℂ)*I) (fun n _ => hnon _ hz n) (fun _ _ => by fun_prop),
      logDeriv_fun_pow (f := fun z : ℂ => z+1) (by fun_prop)]
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'', deriv_add_const, mul_one_div]
  change ‖logDeriv F (p x)‖ ≤ 2*(m : ℝ) at hder
  have hbound : ‖(m : ℂ)/(p x+1)‖ ≤ (m : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (by positivity) (norm_add_one_ge hz.le)
  change ‖∑ n ∈ S, 1/(p x-(γ n : ℂ)*I)‖ ≤ _
  rw [show (∑ n ∈ S, 1/(p x-(γ n : ℂ)*I)) = logDeriv F (p x)+(m : ℂ)/(p x+1) by rw [hidentity]; abel]
  exact (norm_add_le ..).trans (by linarith only [hder, hbound])

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
