import AnalyticNumberTheory.RiemannZeta.LipschitzTaylorBounds
import AnalyticNumberTheory.AnalyticTools.LipschitzWeightContinuation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The continued Lipschitz sum on the disk at every complex weight -/

noncomputable section
open Complex Real Set Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- The spatial Taylor series of the regular Lipschitz sum with entire weight coefficients. -/
def lipschitzDiskContinuation (a : UnitAddCircle) (s z : ℂ) : ℂ :=
  ∑' k : ℕ,lipschitzTaylorCoefficient a k s*z^k

private theorem differentiable_coeff (a : UnitAddCircle) (k : ℕ) :
    Differentiable ℂ (lipschitzTaylorCoefficient a k) := by
  intro s
  have hd := (differentiable_lipschitzBoundaryWeight a (s+(k:ℂ))).comp
    (f:=fun w : ℂ => w+(k:ℂ)) s (differentiableAt_id.add_const (k:ℂ))
  exact (((ascPochhammer ℂ k).differentiableAt.div_const (k.factorial:ℂ)).const_mul ((-1:ℂ)^k)).mul hd

/-- At each spatial point in the open unit disk the Taylor series is entire in the weight. -/
theorem differentiable_lipschitzDiskContinuation_weight {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖<1) :
    Differentiable ℂ (fun s => lipschitzDiskContinuation a s z) := by
  intro s
  let R := ‖s‖+1
  let U := {w : ℂ | ‖w‖<R}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hw : s∈U := by dsimp [U,R];linarith
  obtain ⟨u,hu,H⟩ := lipschitzTaylor_uniform_majorant ha R (norm_nonneg z) hz
  apply DifferentiableWithinAt.differentiableAt _ (hU.mem_nhds hw)
  apply Complex.differentiableOn_tsum_of_summable_norm hu ?_ hU ?_ s hw
  · exact fun k w _ => ((differentiable_coeff a k w).mul_const (z^k)).differentiableWithinAt
  · exact fun k w hw => H k w z (le_of_lt hw) le_rfl

/-- For every complex weight the continued sum is holomorphic on the open unit disk. -/
theorem analyticAt_lipschitzDiskContinuation {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (s : ℂ) {z : ℂ} (hz : ‖z‖<1) :
    AnalyticAt ℂ (lipschitzDiskContinuation a s) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  let U := {w : ℂ | ‖w‖<r}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  obtain ⟨u,hu,H⟩ := lipschitzTaylor_uniform_majorant ha ‖s‖ ((norm_nonneg z).trans hzr.le) hr
  have hd : DifferentiableOn ℂ (lipschitzDiskContinuation a s) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hu ?_ hU ?_
    · exact fun k w _ => ((differentiableAt_id.pow k).const_mul (lipschitzTaylorCoefficient a k s)).differentiableWithinAt
    · exact fun k w hw => H k s w le_rfl (le_of_lt hw)
  exact hd.analyticOnNhd hU z hzr

/-- On the initial weight half-plane the spatial Taylor series equals the ordinary lattice sum. -/
theorem lipschitzDiskContinuation_eq_regularPart {a : ℝ} (ha : a∈Ioc (0:ℝ) 1)
    {s z : ℂ} (hs : 1<s.re) (hz : ‖z‖<1) : lipschitzDiskContinuation a s z=lipschitzRegularPart a s z := by
  apply HasSum.tsum_eq
  apply (hasSum_lipschitzRegularPart_taylor a hs hz).congr_fun
  intro k
  have hk : 1<(s+k).re := by simp;linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [lipschitzTaylorCoefficient,lipschitzBoundaryWeight_eq_regularPart ha hk]
  ring

/-- On the right half of the unit disk the Taylor and damped-series continuations
agree at every weight, by the identity theorem in the weight variable. -/
theorem lipschitzDiskContinuation_eq_weight {a : ℝ} (ha : a∈Ioc (0:ℝ) 1)
    (s : ℂ) {z : ℂ} (hz : ‖z‖<1) (hzr : 0<z.re) :
    lipschitzDiskContinuation a s z=lipschitzWeightContinuation a z s := by
  have hL := (differentiable_lipschitzDiskContinuation_weight ha hz).differentiableOn.analyticOnNhd isOpen_univ
  have hR := (differentiable_lipschitzWeightContinuation ha.1 hzr).differentiableOn.analyticOnNhd isOpen_univ
  have ho : IsOpen {w : ℂ | 1<w.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : (fun w => lipschitzDiskContinuation a w z) =ᶠ[𝓝 (2:ℂ)] lipschitzWeightContinuation a z :=
    eventually_of_mem (ho.mem_nhds (show 1<(2:ℂ).re by norm_num)) fun w hw =>
      (lipschitzDiskContinuation_eq_regularPart ha hw hz).trans (lipschitzWeightContinuation_eq_regularPart ha hw hzr).symm
  exact congrFun (hL.eq_of_eventuallyEq hR he) s

/-- The constant Taylor coefficient gives the interpolated boundary value at the origin. -/
theorem lipschitzDiskContinuation_zero (a : UnitAddCircle) (s : ℂ) :
    lipschitzDiskContinuation a s 0=lipschitzBoundaryWeight a s := by
  rw [lipschitzDiskContinuation,tsum_eq_single 0]
  · simp [lipschitzTaylorCoefficient]
  · intro k hk
    simp [zero_pow hk]

/-- For every weight, approaching zero through the complex right half-plane
gives the same boundary value, for all directions of approach. -/
theorem tendsto_lipschitzWeightContinuation_zero {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (s : ℂ) :
    Tendsto (fun z => lipschitzWeightContinuation a z s) (𝓝[{z : ℂ | 0<z.re}] 0) (𝓝 (lipschitzBoundaryWeight a s)) := by
  rw [←lipschitzDiskContinuation_zero a s]
  apply ((analyticAt_lipschitzDiskContinuation ha s (z:=0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with z (hzr : 0<z.re) hz
  exact lipschitzDiskContinuation_eq_weight ha s (by simpa [Metric.mem_ball] using hz) hzr

end AnalyticNumberTheory.RiemannZeta
