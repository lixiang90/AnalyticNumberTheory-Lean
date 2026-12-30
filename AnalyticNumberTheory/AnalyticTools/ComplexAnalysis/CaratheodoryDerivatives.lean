import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryInterior
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BorelCaratheodory
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Higher Borel–Carathéodory and Landau estimates on open disks -/

noncomputable section
open Metric Complex Set Filter
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f : ℂ → ℂ} {c w : ℂ} {R r M : ℝ}

/-- The uniform interior estimate extends to an open disk without boundary
regularity by approaching the outer radius from below. -/
theorem norm_iteratedDeriv_le_of_re_le_sharp {k : ℕ} (hk : 0 < k)
    (hr : 0 ≤ r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ ball c R, (f z).re ≤ M) (hw : w ∈ closedBall c r) :
    ‖iteratedDeriv k f w‖ ≤ 2*(k.factorial:ℝ)*R/(R-r)^(k+1) * (M-(f c).re) := by
  let B := fun t : ℝ => 2*(k.factorial:ℝ)*t/(t-r)^(k+1) * (M-(f c).re)
  have hb : ∀ᶠ t in 𝓝[<] R, ‖iteratedDeriv k f w‖ ≤ B t := by
    filter_upwards [Ioo_mem_nhdsLT hrR] with t ht
    have hsub : closedBall c t ⊆ ball c R := closedBall_subset_ball ht.2
    exact norm_iteratedDeriv_le_of_re_le_sphere hk hr ht.1 (hf.diffContOnCl_ball hsub)
      (fun z hz => hM z (hsub (sphere_subset_closedBall hz))) hw
  have hc : ContinuousAt B R := by
    have hn : R-r ≠ 0 := (sub_pos.mpr hrR).ne'
    unfold B
    fun_prop (disch := exact pow_ne_zero _ hn)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hc.continuousWithinAt hb

/-- The center estimate for all positive derivative orders with no boundary assumption. -/
theorem norm_iteratedDeriv_center_le_of_re_le_sharp {k : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, (f z).re ≤ M) :
    ‖iteratedDeriv k f c‖ ≤ 2*(k.factorial:ℝ)/R^k * (M-(f c).re) := by
  have h := norm_iteratedDeriv_le_of_re_le_sharp hk le_rfl hR hf hM (mem_closedBall_self le_rfl)
  rw [sub_zero, pow_succ, mul_div_mul_right _ _ hR.ne'] at h
  exact h

/-- If f has no zeros and |f(z)/f(c)| ≤ M, every derivative of its logarithmic
derivative has an explicit bound on the smaller disk. -/
theorem norm_iteratedDeriv_logDeriv_le_of_ne_zero (m : ℕ) (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z / f c‖ ≤ M) (hw : w ∈ closedBall c r) :
    ‖iteratedDeriv m (logDeriv f) w‖ ≤
      2*((m+1).factorial:ℝ)*R/(R-r)^(m+2) * Real.log M := by
  have hR := hr.trans_lt hrR
  obtain ⟨g,hg,hgc,hexp,hder⟩ := exists_holomorphic_log_on_ball hR hf hne
  have hM : 1 ≤ M := by simpa [hne c (mem_ball_self hR)] using hb c (mem_ball_self hR)
  have hre (z : ℂ) (hz : z ∈ ball c R) : (g z).re ≤ Real.log M := by
    rw [← Real.exp_le_exp, ← norm_exp, hexp z hz, Real.exp_log (zero_lt_one.trans_le hM)]
    exact hb z hz
  have he : deriv g =ᶠ[𝓝 w] logDeriv f := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hrR hw)] with z hz using hder z hz
  have h := norm_iteratedDeriv_le_of_re_le_sharp (Nat.succ_pos m) hr hrR hg hre hw
  rwa [iteratedDeriv_succ', he.iteratedDeriv_eq m, hgc, zero_re, sub_zero] at h

/-- First-order Landau bound obtained by taking m = 0 in the all-order estimate. -/
theorem landau_logDeriv_le_of_ne_zero_improved (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z / f c‖ ≤ M) (hw : w ∈ closedBall c r) :
    ‖logDeriv f w‖ ≤ 2*R/(R-r)^2 * Real.log M := by
  simpa using norm_iteratedDeriv_logDeriv_le_of_ne_zero 0 hr hrR hf hne hb hw

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
