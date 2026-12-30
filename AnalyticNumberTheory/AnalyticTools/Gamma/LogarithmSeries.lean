import AnalyticNumberTheory.AnalyticTools.Gamma.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Normal convergence of the logarithm series for reciprocal Gamma -/

noncomputable section
open Filter Complex Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- The logarithm with its linear term removed at the positive integer n+1. -/
def reciprocalGammaLogTerm (n : ℕ) (s : ℂ) : ℂ :=
  log (1 + s / (n+1)) - s / (n+1)

/-- The holomorphic logarithm of Gamma on the principal slit plane,
normalized to be real on the positive ray. -/
def logGamma (s : ℂ) : ℂ :=
  -(log s + (Real.eulerMascheroniConstant:ℂ) * s + ∑' n, reciprocalGammaLogTerm n s)

/-- The arguments of the logarithms stay off the branch cut throughout the slit plane. -/
theorem mem_slitPlane_one_add_div_nat {s : ℂ} (hs : s ∈ slitPlane) (n : ℕ) :
    1 + s / (n+1) ∈ slitPlane := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have he : (n:ℂ)+1 = ((n:ℝ)+1 : ℝ) := by push_cast; rfl
  rw [he, mem_slitPlane_iff,
    add_re, add_im, one_re, one_im, zero_add, div_ofReal_re, div_ofReal_im]
  rcases mem_slitPlane_iff.mp hs with h|h
  · exact Or.inl (add_pos one_pos (div_pos h hn))
  · exact Or.inr (div_ne_zero h hn.ne')

/-- The logarithm of the corrected factor is holomorphic in the slit plane. -/
theorem differentiableOn_reciprocalGammaLogTerm (n : ℕ) :
    DifferentiableOn ℂ (reciprocalGammaLogTerm n) slitPlane := by
  have hd : DifferentiableOn ℂ (fun s : ℂ => s/(n+1)) slitPlane :=
    (differentiable_id.div_const _).differentiableOn
  exact ((hd.const_add 1).clog fun _ hs => mem_slitPlane_one_add_div_nat hs n).sub hd

/-- Past twice the radius of a disk the corrected logarithm has a uniform
inverse-square majorant. -/
theorem norm_reciprocalGammaLogTerm_le {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R)
    {n : ℕ} (hn : 2*R ≤ (n:ℝ)+1) :
    ‖reciprocalGammaLogTerm n s‖ ≤ R^2 / ((n:ℝ)+1)^2 := by
  have ht : 0 < (n:ℝ)+1 := by positivity
  have hn' : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa using Complex.norm_of_nonneg ht.le
  have hle : ‖s / ((n:ℂ)+1)‖ ≤ R / ((n:ℝ)+1) := by
    rw [norm_div, hn']
    exact div_le_div_of_nonneg_right hs ht.le
  have hh := hle.trans (show R / ((n:ℝ)+1) ≤ 1/2 by rw [div_le_iff₀ ht]; linarith)
  have hlt := hh.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hinv : (1 - ‖s/((n:ℂ)+1)‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hlt) two_pos]
    linarith
  refine (norm_log_one_add_sub_self_le hlt).trans ?_
  calc
    _ ≤ ‖s / ((n:ℂ)+1)‖^2 * 2 / 2 := by gcongr
    _ = ‖s / ((n:ℂ)+1)‖^2 := by ring
    _ ≤ _ := by rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private theorem logTerm_bound (R : ℝ) :
    Summable (fun n : ℕ => R^2 / ((n:ℝ)+1)^2) ∧
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Metric.closedBall (0:ℂ) R,
      ‖reciprocalGammaLogTerm n s‖ ≤ R^2 / ((n:ℝ)+1)^2 := by
  constructor
  · have h := (Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two
    rw [← summable_nat_add_iff 1] at h
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using h.mul_left (R^2)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*R)] with n hn
    exact fun _ hs => norm_reciprocalGammaLogTerm_le (by simpa using hs) (by linarith)

/-- The corrected logarithms are absolutely summable at each parameter. -/
theorem summable_reciprocalGammaLogTerm (s : ℂ) :
    Summable (fun n => reciprocalGammaLogTerm n s) := by
  obtain ⟨hu,hb⟩ := logTerm_bound ‖s‖
  exact hu.of_norm_bounded_eventually_nat (hb.mono fun _ h => h s (by simp))

/-- The series of logarithmic corrections converges uniformly on every bounded disk. -/
theorem tendstoUniformlyOn_reciprocalGammaLogTerm (R : ℝ) :
    TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, reciprocalGammaLogTerm n s)
      (fun s => ∑' n, reciprocalGammaLogTerm n s) atTop (Metric.closedBall 0 R) :=
  tendstoUniformlyOn_tsum_nat_eventually (logTerm_bound R).1 (logTerm_bound R).2

/-- Holomorphy of the sum on any open set where all the factors are holomorphic.
The shifted branch domain is larger than the principal slit plane. -/
theorem differentiableOn_tsum_reciprocalGammaLogTerm {D : Set ℂ}
    (ho : IsOpen D) (hd : ∀ n, DifferentiableOn ℂ (reciprocalGammaLogTerm n) D) :
    DifferentiableOn ℂ (fun s => ∑' n, reciprocalGammaLogTerm n s) D := by
  intro s hs
  let U := Metric.ball (0:ℂ) (‖s‖+1) ∩ D
  have hU : IsOpen U := Metric.isOpen_ball.inter ho
  have hm : s ∈ U := ⟨by simp, hs⟩
  have ht := (tendstoUniformlyOn_reciprocalGammaLogTerm (‖s‖+1)).mono
    (show U ⊆ Metric.closedBall 0 (‖s‖+1) from fun _ h => Metric.ball_subset_closedBall h.1)
  have hdiff := ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun N => DifferentiableOn.fun_sum fun n _ =>
      (hd n).mono (inter_subset_right)) hU
  exact (hdiff.differentiableAt (hU.mem_nhds hm)).differentiableWithinAt

/-- The logarithm series defines a holomorphic branch on the slit plane. -/
theorem differentiableOn_logGamma : DifferentiableOn ℂ logGamma slitPlane := by
  have hd := differentiableOn_tsum_reciprocalGammaLogTerm isOpen_slitPlane
    differentiableOn_reciprocalGammaLogTerm
  have hl : DifferentiableOn ℂ log slitPlane :=
    fun _ hs => (Complex.differentiableAt_log hs).differentiableWithinAt
  exact ((hl.add ((differentiable_const _).mul differentiable_id).differentiableOn).add hd).neg

/-- Analyticity of the normalized logarithm throughout its domain. -/
theorem analyticOnNhd_logGamma : AnalyticOnNhd ℂ logGamma slitPlane :=
  differentiableOn_logGamma.analyticOnNhd isOpen_slitPlane

end AnalyticNumberTheory.AnalyticTools.Gamma
