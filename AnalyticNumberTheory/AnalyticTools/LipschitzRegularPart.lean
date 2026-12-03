import AnalyticNumberTheory.AnalyticTools.ShiftedLipschitz
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The regular part of a shifted Lipschitz lattice sum near the origin -/

noncomputable section
open Set Real Complex Filter
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

/-- The nonzero vertical lattice modes, with zero assigned at the omitted index. -/
def lipschitzRegularTerm (a : ℝ) (s z : ℂ) (n : ℤ) : ℂ :=
  if n=0 then 0 else Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))*(z+(n:ℂ)*I)^(-s)

/-- The sum remaining after the singular zero mode has been removed. -/
def lipschitzRegularPart (a : ℝ) (s z : ℂ) : ℂ := ∑' n : ℤ,lipschitzRegularTerm a s z n

/-- A summable majorant on each closed disk of radius less than one for Re s > 1.
The estimate itself already holds for all nonnegative Re s. -/
theorem norm_lipschitzRegularTerm_le (a : ℝ) {s z : ℂ} (hs : 0≤s.re) {r : ℝ} (hr : r<1)
    (hz : ‖z‖≤r) (n : ℤ) :
    ‖lipschitzRegularTerm a s z n‖≤
      |(n:ℝ)|^(-s.re)*((1-r)^(-s.re)*Real.exp (π*|s.im|)) := by
  by_cases hn : n=0
  · rw [lipschitzRegularTerm,ite_eq_left hn,norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.le) _) (Real.exp_pos _).le)
  have hN : 1≤|(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hp : 0 < |(n:ℝ)| := zero_lt_one.trans_le hN
  have hr₀ := (norm_nonneg z).trans hz
  have hnorm : (1-r)*|(n:ℝ)|≤‖z+(n:ℂ)*I‖ := by
    have h := norm_sub_le (z+(n:ℂ)*I) z
    rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast] at h
    nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hN)]
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (sub_pos.mpr hr) hp) hnorm (neg_nonpos.mpr hs)
  rw [Real.mul_rpow (sub_nonneg.mpr hr.le) (abs_nonneg _)] at hpow
  have he : ‖Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
  rw [lipschitzRegularTerm,ite_eq_right hn,norm_mul,he,one_mul]
  have h := norm_cpow_le_arg_bound (z+(n:ℂ)*I) (-s)
  simp only [Complex.neg_re,Complex.neg_im,abs_neg] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq (by ring))

private theorem translate_slit {z : ℂ} (hz : ‖z‖<1) {n : ℤ} (hn : n≠0) :
    z+(n:ℂ)*I∈Complex.slitPlane := by
  refine Or.inr ?_
  intro he
  have hN : 1≤|(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have him : z.im= -(n:ℝ) := eq_neg_of_add_eq_zero_left (by simpa using he)
  have h := Complex.abs_im_le_norm z
  rw [him,abs_neg] at h
  linarith

/-- Each nonzero lattice mode differentiates to the mode at the next weight,
with multiplier -s. The omitted zero term satisfies the same identity. -/
theorem hasDerivAt_lipschitzRegularTerm (a : ℝ) (s : ℂ) {z : ℂ} (hz : ‖z‖<1) (n : ℤ) :
    HasDerivAt (fun w => lipschitzRegularTerm a s w n) (-s*lipschitzRegularTerm a (s+1) z n) z := by
  by_cases hn : n=0
  · simp only [lipschitzRegularTerm,ite_eq_left hn,mul_zero]
    exact hasDerivAt_const _ _
  · have h := (((hasDerivAt_id' z).add_const ((n:ℂ)*I)).cpow_const (c:=-s) (translate_slit hz hn)).const_mul
      (Complex.exp (2*π*I*(n:ℂ)*(a:ℂ)))
    simp only [lipschitzRegularTerm,ite_eq_right hn]
    convert h using 1
    rw [show -(s+1)= -s-1 by ring];ring

/-- For every weight with Re s > 1 the regular lattice sum is holomorphic on
the open unit disk, including the origin. -/
theorem analyticAt_lipschitzRegularPart (a : ℝ) {s z : ℂ} (hs : 1<s.re) (hz : ‖z‖<1) :
    AnalyticAt ℂ (lipschitzRegularPart a s) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  let U := {w : ℂ | ‖w‖<r}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hd : DifferentiableOn ℂ (lipschitzRegularPart a s) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      ((Real.summable_abs_int_rpow hs).mul_right ((1-r)^(-s.re)*Real.exp (π*|s.im|))) ?_ hU ?_
    · exact fun n w hw => (hasDerivAt_lipschitzRegularTerm a s (lt_trans hw hr) n).differentiableAt.differentiableWithinAt
    · intro n w hw
      exact norm_lipschitzRegularTerm_le a (zero_lt_one.trans hs).le hr (le_of_lt hw) n
  exact hd.analyticOnNhd hU z hzr

/-- The full twisted lattice row is the sum of its zero mode and its regular part. -/
theorem lipschitz_row_eq_singular_add_regular (a : ℝ) (z : ℂ) {s : ℂ} (hs : 1<s.re) :
    (∑' n : ℤ,Complex.exp (2*π*I*(n:ℂ)*(a:ℂ))/(z+(n:ℂ)*I)^s)=z^(-s)+lipschitzRegularPart a s z := by
  have h := (summable_lipschitz_twisted_row a z hs).tsum_eq_add_tsum_ite 0
  simpa only [Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,add_zero,div_eq_mul_inv,
    one_mul,←Complex.cpow_neg,lipschitzRegularPart,lipschitzRegularTerm] using h

end AnalyticNumberTheory.AnalyticTools
