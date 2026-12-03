import AnalyticNumberTheory.DirichletSeries.PolylogHankel
import AnalyticNumberTheory.DirichletSeries.PolylogMellin

/-! # The slit-plane polylogarithm at every complex weight -/

noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

/-- The Mellin integral divided by Γ(s) on Re s>0, continued across the
remaining weights by Γ(1-s) times the normalized Hankel integral. -/
def polylogContinuation (s z : ℂ) : ℂ :=
  if 0<s.re then mellin (fun t : ℝ => polylogMellinKernel z t) s/Complex.Gamma s
  else Complex.Gamma (1-s)*polylogHankel s z

/-- On the right half-plane the continuation uses the absolutely convergent
positive-ray Mellin representation, including every positive integer. -/
theorem polylogContinuation_eq_mellin {s : ℂ} (hs : 0<s.re) (z : ℂ) :
    polylogContinuation s z=mellin (fun t : ℝ => polylogMellinKernel z t) s/Complex.Gamma s :=
  ite_eq_left hs

/-- For Re s<1 the continuation equals Γ(1-s) times the normalized contour.
The overlap 0<Re s<1 follows from the gamma reflection identity. -/
theorem polylogContinuation_eq_hankel {s z : ℂ} (hz : z∈polylogSlitPlane) (hs : s.re<1) :
    polylogContinuation s z=Complex.Gamma (1-s)*polylogHankel s z := by
  by_cases h₀ : 0<s.re
  · obtain ⟨X,hX⟩ := exists_polylogHankelRadius hz
    have hg := Complex.Gamma_ne_zero_of_re_pos h₀
    have hr := Complex.Gamma_ne_zero_of_re_pos (show 0<(1-s).re by simpa using sub_pos.mpr hs)
    have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsine : Complex.sin ((π:ℂ)*s)≠0 := by
      intro h;have hG := Complex.Gamma_mul_Gamma_one_sub s
      rw [h,div_zero] at hG;exact mul_ne_zero hg hr hG
    have hG := (eq_div_iff hsine).mp (Complex.Gamma_mul_Gamma_one_sub s)
    rw [polylogContinuation_eq_mellin h₀,polylogHankel_eq_of_radius hz hX,polylogHankel_fixed_eq_mellin hz hX h₀]
    field_simp [hg,hπ]
    rw [mul_comm (π:ℂ) s] at hG
    linear_combination -(mellin (fun t : ℝ => polylogMellinKernel z t) s)*hG
  · exact ite_eq_right h₀

/-- At every fixed point of the slit plane the continued polylogarithm is
entire in s. In particular the positive integral weights are regular. -/
theorem differentiable_polylogContinuation_weight {z : ℂ} (hz : z∈polylogSlitPlane) :
    Differentiable ℂ (fun s => polylogContinuation s z) := by
  intro s
  by_cases h₀ : 0<s.re
  · have hG := Complex.differentiableAt_Gamma s (fun n e => by rw [e] at h₀;simp at h₀;exact (Nat.cast_nonneg (α:=ℝ) n).not_gt h₀)
    apply ((polylogMellinKernel_properties hz h₀).2.div hG (Complex.Gamma_ne_zero_of_re_pos h₀)).congr_of_eventuallyEq
    exact eventually_of_mem ((isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_re).mem_nhds h₀)
      fun w hw => polylogContinuation_eq_mellin hw z
  · have hs : s.re<1 := lt_of_le_of_lt (le_of_not_gt h₀) zero_lt_one
    have hG := Complex.differentiableAt_Gamma (1-s) (fun n e => by
      have h := congrArg Complex.re e;simp at h;linarith [Nat.cast_nonneg (α:=ℝ) n])
    apply ((hG.comp (f:=fun w : ℂ => 1-w) s ((differentiableAt_const 1).sub differentiableAt_id)).mul
      (differentiable_polylogHankel_weight hz s)).congr_of_eventuallyEq
    exact eventually_of_mem ((isOpen_lt Complex.continuous_re (continuous_const (y:=(1:ℝ)))).mem_nhds hs)
      fun w hw => polylogContinuation_eq_hankel hz hw

/-- The continuation agrees with the defining power series on the whole
open unit disk, at every complex weight. -/
theorem polylogContinuation_eq_series {z : ℂ} (hz : ‖z‖<1) (s : ℂ) :
    polylogContinuation s z=polylogarithm s z := by
  apply congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    ((differentiable_polylogContinuation_weight (mem_polylogSlitPlane_of_norm_lt_one hz)).differentiableOn.analyticOnNhd isOpen_univ)
    ((differentiable_polylogarithm_weight hz).differentiableOn.analyticOnNhd isOpen_univ) (z₀:=(1:ℂ)) ?_) s
  filter_upwards [(isOpen_lt (continuous_const (y:=(0:ℝ))) Complex.continuous_re).mem_nhds
    (show 0<(1:ℂ).re by norm_num)] with w hw
  rw [polylogContinuation_eq_mellin hw,(polylogarithm_mellin hz hw).2,mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hw)]

/-- The normalized contour is the entire product of the continued polylogarithm
with the reciprocal gamma function at 1-s. -/
theorem polylogHankel_eq_div_gamma {z : ℂ} (hz : z∈polylogSlitPlane) (s : ℂ) :
    polylogHankel s z=polylogContinuation s z/Complex.Gamma (1-s) := by
  have hR : Differentiable ℂ (fun w : ℂ => polylogContinuation w z/Complex.Gamma (1-w)) := by
    simp only [div_eq_mul_inv]
    exact (differentiable_polylogContinuation_weight hz).mul (Complex.differentiable_one_div_Gamma.comp
      (show Differentiable ℂ (fun w : ℂ => 1-w) by fun_prop))
  apply congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    ((differentiable_polylogHankel_weight hz).differentiableOn.analyticOnNhd isOpen_univ)
    (hR.differentiableOn.analyticOnNhd isOpen_univ) (z₀:=(0:ℂ)) ?_) s
  filter_upwards [(isOpen_lt Complex.continuous_re (continuous_const (y:=(1:ℝ)))).mem_nhds
    (show (0:ℂ).re<1 by norm_num)] with w hw
  rw [polylogContinuation_eq_hankel hz hw,mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos
    (show 0<(1-w).re by simpa using sub_pos.mpr hw))]

/-- At each positive integer the normalized contour vanishes for all slit
parameters, including those beyond the disk of convergence. -/
theorem polylogHankel_positive_integer {z : ℂ} (hz : z∈polylogSlitPlane) (n : ℕ) :
    polylogHankel ((n:ℂ)+1) z=0 := by
  rw [polylogHankel_eq_div_gamma hz,show 1-((n:ℂ)+1)= -(n:ℂ) by ring,Complex.Gamma_neg_nat_eq_zero,div_zero]

end AnalyticNumberTheory.DirichletSeries
