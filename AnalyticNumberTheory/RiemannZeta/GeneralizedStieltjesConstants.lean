import AnalyticNumberTheory.RiemannZeta.StieltjesCutoffs
import Mathlib.Analysis.Complex.TaylorSeries

/-! # Generalized Stieltjes constants and the full Hurwitz Laurent expansion -/

noncomputable section
open Complex Real Set Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- The mth generalized Stieltjes constant, normalized so that the coefficient
of (s-1)^m in the regular Hurwitz expansion is (-1)^m γ_m(a)/m!. -/
def generalizedStieltjesConstant (a : UnitAddCircle) (m : ℕ) : ℝ :=
  ((-1:ℂ)^m*iteratedDeriv m (hurwitzZetaRegularPart a) 1).re

private theorem tendsto_derivatives {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (m : ℕ) :
    Tendsto (fun N => iteratedDeriv m (hurwitzPoleApproximant a N) 1) atTop
      (𝓝 (iteratedDeriv m (hurwitzPoleCancelled a) 1)) := by
  let U := {z : ℂ | 1/2<z.re ∧ ‖z‖<2}
  have hU : IsOpen U := (isOpen_lt (continuous_const (y:=(1/2:ℝ))) Complex.continuous_re).inter
    (isOpen_lt continuous_norm (continuous_const (y:=(2:ℝ))))
  have hmem : (1:ℂ)∈U := by change 1/2<(1:ℂ).re ∧ ‖(1:ℂ)‖<2;norm_num
  have H (k : ℕ) : TendstoLocallyUniformlyOn (fun N => iteratedDeriv k (hurwitzPoleApproximant a N))
      (iteratedDeriv k (hurwitzPoleCancelled a)) atTop U := by
    induction k with
    | zero =>
      simp only [iteratedDeriv_zero]
      apply (tendstoUniformlyOn_hurwitzPoleApproximant ha (δ:=1/2) (by norm_num) 2 (by norm_num)).tendstoLocallyUniformlyOn.mono
      exact fun z hz => ⟨hz.1.le,hz.2.le⟩
    | succ k ih =>
      have hd (N : ℕ) : Differentiable ℂ (iteratedDeriv k (hurwitzPoleApproximant a N)) :=
        (differentiable_hurwitzPoleApproximant ha.1 N).contDiff.differentiable_iteratedDeriv k
          (n:=⊤) (by simp)
      simpa only [Function.comp_def,iteratedDeriv_succ] using ih.deriv (.of_forall fun N => (hd N).differentiableOn) hU
  exact (H m).tendsto_at hmem

private theorem tendsto_cutoff_complex {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (m : ℕ) :
    Tendsto (fun N => (stieltjesCutoff a m N:ℂ)) atTop
      (𝓝 ((-1:ℂ)^m*iteratedDeriv m (hurwitzZetaRegularPart a) 1)) := by
  have H := tendsto_derivatives ha (m+1)
  simp only [iteratedDeriv_hurwitzPoleApproximant_one ha.1,iteratedDeriv_hurwitzPoleCancelled_one] at H
  have hne : (m:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have he : (-1:ℂ)^m*(-1)^m=1 := by rw [←mul_pow];simp
  have h := (H.div_const ((m:ℂ)+1)).const_mul ((-1:ℂ)^m)
  rw [mul_div_cancel_left₀ _ hne] at h
  apply h.congr
  intro N
  rw [mul_assoc,mul_div_cancel_left₀ _ hne,←mul_assoc,he,one_mul]

/-- The defining real cutoff limit exists for every nonnegative logarithmic order
and every shift in the positive fundamental interval. -/
theorem tendsto_stieltjesCutoff {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (m : ℕ) :
    Tendsto (stieltjesCutoff a m) atTop (𝓝 (generalizedStieltjesConstant a m)) := by
  simpa only [Function.comp_def,Complex.ofReal_re,generalizedStieltjesConstant] using
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_cutoff_complex ha m)

/-- The signed complex derivatives at the pole are real and equal the constants
defined by the logarithmic cutoffs. -/
theorem ofReal_generalizedStieltjesConstant (a : UnitAddCircle) (m : ℕ) :
    (generalizedStieltjesConstant a m:ℂ)=(-1:ℂ)^m*iteratedDeriv m (hurwitzZetaRegularPart a) 1 := by
  let b := AddCircle.equivIoc (1:ℝ) 0 a
  have hb : (b:ℝ)∈Ioc (0:ℝ) 1 := by simpa only [zero_add] using b.property
  have he : ((b:ℝ):UnitAddCircle)=a := AddCircle.coe_equivIoc
  rw [←he]
  exact tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_stieltjesCutoff hb m))
    (tendsto_cutoff_complex hb m)

/-- The entire regular part is the absolutely convergent Stieltjes expansion
at every complex point, including the center. -/
theorem hasSum_hurwitzStieltjesExpansion (a : UnitAddCircle) (s : ℂ) :
    HasSum (fun m : ℕ => (-1:ℂ)^m*(generalizedStieltjesConstant a m:ℂ)/(m.factorial:ℂ)*(s-1)^m)
      (hurwitzZetaRegularPart a s) := by
  apply (Complex.hasSum_taylorSeries_of_entire (differentiable_hurwitzZetaRegularPart a) 1 s).congr_fun
  intro m
  have he : (-1:ℂ)^m*(-1)^m=1 := by rw [←mul_pow];simp
  rw [ofReal_generalizedStieltjesConstant a m,←mul_assoc,he,one_mul]
  simp only [smul_eq_mul];ring

/-- The Laurent expansion of Hurwitz zeta on the full punctured plane. -/
theorem hurwitzZeta_laurent_stieltjes (a : UnitAddCircle) {s : ℂ} (hs : s≠1) :
    hurwitzZeta a s=(s-1)⁻¹+
      ∑' m : ℕ,(-1:ℂ)^m*(generalizedStieltjesConstant a m:ℂ)/(m.factorial:ℂ)*(s-1)^m := by
  rw [hurwitzZeta_eq_pole_add_regularPart a hs,(hasSum_hurwitzStieltjesExpansion a s).tsum_eq]

end AnalyticNumberTheory.RiemannZeta
