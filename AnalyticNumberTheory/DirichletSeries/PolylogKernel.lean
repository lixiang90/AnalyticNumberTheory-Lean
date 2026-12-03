import AnalyticNumberTheory.AnalyticTools.Transforms
import Mathlib.Analysis.Complex.Convex

/-! # The geometric polylogarithm kernel on the plane cut from one to infinity -/

noncomputable section
open Complex Real Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries

/-- The complex plane cut along the real ray [1,∞). -/
def polylogSlitPlane : Set ℂ := {z | z.re<1 ∨ z.im≠0}

/-- The slit domain is open. -/
theorem isOpen_polylogSlitPlane : IsOpen polylogSlitPlane :=
  (isOpen_lt Complex.continuous_re continuous_const).union (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- The open unit disk lies in the slit domain. -/
theorem mem_polylogSlitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖<1) : z∈polylogSlitPlane :=
  Or.inl ((Complex.re_le_norm z).trans_lt hz)

/-- Positive real radial contraction stays off the cut, including contraction
to zero. Hence the whole slit domain is connected. -/
theorem isPreconnected_polylogSlitPlane : IsPreconnected polylogSlitPlane := by
  suffices H : StarConvex ℝ (0:ℂ) polylogSlitPlane from
    (H.isPathConnected (Or.inl (by norm_num : (0:ℂ).re<1))).isConnected.isPreconnected
  intro y hy a b ha hb hab
  simp only [smul_zero,zero_add]
  rcases eq_or_lt_of_le hb with h | h
  · simp only [←h,zero_smul];exact Or.inl (by norm_num)
  rcases hy with hy | hy
  · left
    rw [Complex.smul_re,smul_eq_mul]
    nlinarith [mul_pos h (sub_pos.mpr hy)]
  · right
    rw [Complex.smul_im,smul_eq_mul]
    exact mul_ne_zero h.ne' hy

/-- The kernel whose geometric expansion has coefficients z^n. -/
def polylogMellinKernel (z w : ℂ) : ℂ :=
  z*Complex.exp (-w)/(1-z*Complex.exp (-w))

private theorem denominator_ne {z : ℂ} (hz : z∈polylogSlitPlane) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    1-z*(u:ℂ)≠0 := by
  rcases eq_or_lt_of_le hu.1 with h|h
  · simp [←h]
  intro he
  rcases hz with hz|hz
  · have hr := congrArg Complex.re he
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] at hr
    nlinarith [mul_pos h (sub_pos.mpr hz),hu.2]
  · have hi := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.zero_im,zero_sub,neg_eq_zero] at hi
    exact mul_ne_zero hz h.ne' hi

/-- Uniform positive separation of the geometric denominator from zero over
the compact range of exp(-t) for t ≥ 0. -/
theorem exists_polylog_denominator_lower_bound {z : ℂ} (hz : z∈polylogSlitPlane) :
    ∃ d : ℝ,0<d ∧ ∀ u∈Icc (0:ℝ) 1,d≤‖1-z*(u:ℂ)‖ := by
  let f (u : ℝ) := ‖1-z*(u:ℂ)‖
  have hc : Continuous f := by dsimp [f];fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  exact ⟨f u,norm_pos_iff.mpr (denominator_ne hz hu),fun _ hy => hm hy⟩

/-- On the nonnegative ray the kernel decays exponentially, with a single
constant valid also at the endpoint t=0. -/
theorem exists_polylog_kernel_decay {z : ℂ} (hz : z∈polylogSlitPlane) :
    ∃ C : ℝ,0≤C ∧ ∀ t : ℝ,0≤t → ‖polylogMellinKernel z t‖≤C*Real.exp (-t) := by
  obtain ⟨d,hd,h⟩ := exists_polylog_denominator_lower_bound hz
  refine ⟨‖z‖/d,div_nonneg (norm_nonneg z) hd.le,fun t ht => ?_⟩
  have he : Real.exp (-t)∈Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [polylogMellinKernel,←Complex.ofReal_neg,←Complex.ofReal_exp,norm_div,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg he.1,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hd (h _ he)

/-- The kernel is holomorphic in its integration variable at each point of
the nonnegative real ray. -/
theorem differentiableAt_polylogMellinKernel_real {z : ℂ} (hz : z∈polylogSlitPlane) {t : ℝ} (ht : 0≤t) :
    DifferentiableAt ℂ (polylogMellinKernel z) (t:ℂ) := by
  have he := denominator_ne hz (u:=Real.exp (-t)) ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [Complex.ofReal_exp,Complex.ofReal_neg] at he
  unfold polylogMellinKernel
  fun_prop (disch := exact he)

/-- Exponential decay of the slit-plane kernel in the positive real direction. -/
theorem polylogMellinKernel_isBigO_atTop {z : ℂ} (hz : z∈polylogSlitPlane) :
    (fun t : ℝ => polylogMellinKernel z t)=O[atTop] fun t => Real.exp (-1*t) := by
  obtain ⟨C,_,h⟩ := exists_polylog_kernel_decay hz
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [neg_one_mul,Real.norm_of_nonneg (Real.exp_pos _).le] using h t ht

/-- The Mellin transform converges absolutely and is holomorphic in Re s>0. -/
theorem polylogMellinKernel_properties {z : ℂ} (hz : z∈polylogSlitPlane) {s : ℂ} (hs : 0<s.re) :
    MellinConvergent (fun t : ℝ => polylogMellinKernel z t) s ∧
      DifferentiableAt ℂ (mellin (fun t : ℝ => polylogMellinKernel z t)) s := by
  obtain ⟨C,hC,h⟩ := exists_polylog_kernel_decay hz
  have hloc : LocallyIntegrableOn (fun t : ℝ => polylogMellinKernel z t) (Ioi 0) := by
    apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
    intro t ht
    exact ((differentiableAt_polylogMellinKernel_real hz (le_of_lt ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have htop := polylogMellinKernel_isBigO_atTop hz
  have hbot : (fun t : ℝ => polylogMellinKernel z t)=O[𝓝[>] 0] fun t => t^(-(0:ℝ)) := by
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    simp only [neg_zero,Real.rpow_zero,norm_one,mul_one]
    exact (h t ht.le).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
  exact ⟨mellinConvergent_of_isBigO_rpow_exp zero_lt_one hloc htop hbot hs,
    mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hloc htop hbot hs⟩

end AnalyticNumberTheory.DirichletSeries
