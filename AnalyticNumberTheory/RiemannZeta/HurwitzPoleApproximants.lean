import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurinBounds
import AnalyticNumberTheory.RiemannZeta.HurwitzRegularPart
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Entire finite approximants to the pole-cancelled Hurwitz function -/

noncomputable section
open Set Complex Real Finset Filter MeasureTheory HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.RiemannZeta

/-- Multiplying the elementary cutoff formula by s-1 gives an entire approximant. -/
def hurwitzPoleApproximant (a : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  (s-1)*(∑ n∈Finset.Icc 0 N,((n:ℂ)+(a:ℂ))^(-s))+((N:ℝ)+a:ℝ)^(1-s:ℂ)

/-- The entire interpolation of (s-1)ζ(s,a), with value one at the pole. -/
def hurwitzPoleCancelled (a : UnitAddCircle) (s : ℂ) : ℂ := 1+(s-1)*hurwitzZetaRegularPart a s

/-- Every finite approximant is entire as a function of the weight. -/
theorem differentiable_hurwitzPoleApproximant {a : ℝ} (ha : 0<a) (N : ℕ) :
    Differentiable ℂ (hurwitzPoleApproximant a N) := by
  intro s
  have hn (n : ℕ) : (n:ℂ)+(a:ℂ)≠0 := by exact_mod_cast (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) ha).ne'
  have hsum : DifferentiableAt ℂ (fun s : ℂ => ∑ n∈Finset.Icc 0 N,((n:ℂ)+(a:ℂ))^(-s)) s :=
    DifferentiableAt.fun_sum fun n _ => differentiableAt_id.neg.const_cpow (Or.inl (hn n))
  exact ((differentiableAt_id.sub_const 1).mul hsum).add
    (((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl (by simpa using hn N)))

/-- Explicit first-order remainder uniform at the pole as well as off it. -/
theorem norm_hurwitzPoleApproximant_sub_le {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) (N : ℕ) {s : ℂ} (hs : 0<s.re) :
    ‖hurwitzPoleApproximant a N s-hurwitzPoleCancelled a s‖≤
      ‖s-1‖*(1/2+‖s‖/(2*s.re))*((N:ℝ)+a)^(-s.re) := by
  have hp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) ha.1
  by_cases he : s=1
  · subst s;simp [hurwitzPoleApproximant,hurwitzPoleCancelled]
  have H := hurwitzZeta_eq_eulerMaclaurin_real_cutoff ha (Nat.cast_nonneg (α:=ℝ) N) hs he
  rw [hurwitzZeta_eq_pole_add_regularPart a he,Nat.floor_natCast] at H
  let I := ∫ t in Ioi (N:ℝ),hurwitzBernoulliIntegrand 1 a s t
  have eqn : hurwitzPoleApproximant a N s-hurwitzPoleCancelled a s=
      (s-1)*(s*I-(sawtooth (N:ℝ):ℂ)*(((N:ℝ)+a:ℝ):ℂ)^(-s)) := by
    unfold hurwitzPoleApproximant hurwitzPoleCancelled
    dsimp only [I]
    field_simp [sub_ne_zero.mpr he] at H
    linear_combination -H
  have hb := norm_hurwitzBernoulliTail_le 1 hp (M:=1/2)
    (fun t => by simpa only [bernoulliKernel_one] using sawtooth_abs_le t) (s:=s) (by simpa using hs)
  simp only [Nat.cast_one,show 1-s.re-1= -s.re by ring,add_sub_cancel_right] at hb
  have hscale : 0≤((N:ℝ)+a)^(-s.re) := Real.rpow_nonneg hp.le _
  rw [eqn,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.neg_re]
  calc
    _ ≤ ‖s‖*(1/2*(((N:ℝ)+a)^(-s.re)/s.re))+1/2*((N:ℝ)+a)^(-s.re) :=
      add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (mul_le_mul_of_nonneg_right (sawtooth_abs_le _) hscale)
    _ = _ := by ring

/-- Uniform convergence wherever the weight is bounded and its real part is
bounded below by a positive number. This includes neighborhoods of s=1. -/
theorem tendstoUniformlyOn_hurwitzPoleApproximant {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) {δ : ℝ}
    (hδ : 0<δ) (R : ℝ) (hR : 0≤R) :
    TendstoUniformlyOn (hurwitzPoleApproximant a) (hurwitzPoleCancelled a) atTop {s : ℂ | δ≤s.re ∧ ‖s‖≤R} := by
  let C := (R+1)*(1/2+R/(2*δ))
  have ht := (tendsto_rpow_neg_atTop hδ).comp (tendsto_atTop_add_const_right atTop a
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlim : Tendsto (fun N : ℕ => C*((N:ℝ)+a)^(-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ht.const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε,eventually_ge_atTop (1:ℕ)] with N hN hn
  intro s h
  obtain ⟨hs,hb⟩ := h
  rw [dist_comm,dist_eq_norm]
  apply (norm_hurwitzPoleApproximant_sub_le ha N (hδ.trans_le hs)).trans_lt
  apply lt_of_le_of_lt _ hN
  have hx : 1≤(N:ℝ)+a := by linarith only [show (1:ℝ)≤N by exact_mod_cast hn,ha.1]
  have hσ := hδ.trans_le hs
  have h₁ : ‖s-1‖≤R+1 := (norm_sub_le s 1).trans (by rw [norm_one];exact add_le_add hb le_rfl)
  have h₂ : ‖s‖/(2*s.re)≤R/(2*δ) := div_le_div₀ (by positivity) hb (by positivity) (by linarith only [hs])
  exact mul_le_mul (mul_le_mul h₁ (add_le_add le_rfl h₂) (by positivity) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hs)) (by positivity) (by dsimp [C];positivity)

end AnalyticNumberTheory.RiemannZeta
