import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmEuler
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerBounds

/-! # Uniform quantitative convergence of Euler's logarithmic approximations -/

noncomputable section
open Filter Complex Set Finset
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- A telescoping majorant for the logarithmic tail. No distance to the cut is needed. -/
theorem norm_reciprocalGammaLogTerm_tail_le {N : ℕ} (hN : 0 < N) {s : ℂ} {R : ℝ}
    (hs : ‖s‖ ≤ R) (hr : 2*R ≤ N+1) :
    ‖(∑' n, reciprocalGammaLogTerm n s) -
      ∑ n ∈ range N, reciprocalGammaLogTerm n s‖ ≤ R^2 / N := by
  let S := fun m => ∑ n ∈ range m, reciprocalGammaLogTerm n s
  have hb (m : ℕ) (hm : N ≤ m) : ‖S m - S N‖ ≤ R^2 / N - R^2 / m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have ht : 0 < (m:ℝ) := by exact_mod_cast hN.trans_le hm
      have h := norm_reciprocalGammaLogTerm_le (n := m) hs
        (hr.trans (add_le_add_left (Nat.cast_le.mpr hm) _))
      have he : R^2 / ((m:ℝ)+1)^2 ≤ R^2 / m - R^2 / ((m:ℝ)+1) := by
        field_simp
        nlinarith [sq_nonneg R]
      rw [show S (m+1) = S m + reciprocalGammaLogTerm m s from sum_range_succ _ m,
        add_sub_right_comm, Nat.cast_succ]
      exact (norm_add_le _ _).trans (by linarith)
  have ht : Tendsto S atTop (𝓝 (∑' n, reciprocalGammaLogTerm n s)) :=
    (summable_reciprocalGammaLogTerm s).hasSum.tendsto_sum_nat
  apply le_of_tendsto (ht.sub_const (S N)).norm
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hb m hm).trans (sub_le_self _ (by positivity))

private theorem harmonic_gap {N : ℕ} (hN : 0 < N) :
    ‖(((harmonic N:ℚ) : ℂ) - (Real.log N : ℂ)) - (Real.eulerMascheroniConstant : ℂ)‖ ≤
      1/(2*(N:ℝ)) := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  simp only [Real.eulerMascheroniSeq', hN.ne', ↓reduceIte] at h
  have h' := (harmonic_euler_remainder_bounds hN (le_refl 1)).1
  simp [harmonicEulerCorrection] at h'
  have he : ((harmonic N:ℚ) : ℂ) = (((harmonic N:ℚ) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, ← ofReal_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr h)]
  simpa only [one_div, mul_inv_rev] using h'.le

/-- The Euler approximation has error at most (R²+R/2)/N on the slit plane
within distance R of one, provided 2R ≤ N+1. -/
theorem norm_logGammaEuler_sub_le {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ∈ slitPlane)
    {R : ℝ} (hb : ‖s-1‖ ≤ R) (hr : 2*R ≤ N+1) :
    ‖logGammaEuler N s - logGamma s‖ ≤ (R^2 + R/2) / N := by
  have he : logGammaEuler N s - logGamma s =
      ((∑' n, reciprocalGammaLogTerm n (s-1)) -
        ∑ n ∈ range N, reciprocalGammaLogTerm n (s-1)) -
      ((((harmonic N:ℚ) : ℂ) - (Real.log N : ℂ)) - (Real.eulerMascheroniConstant : ℂ)) *
        (s-1) := by
    rw [logGammaEuler_eq, logGamma_eq_shifted_series hs]
    ring
  rw [he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, show (R^2 + R/2) / N = R^2 / N + 1/(2*(N:ℝ))*R by ring]
  exact add_le_add (norm_reciprocalGammaLogTerm_tail_le hN hb hr)
    (mul_le_mul (harmonic_gap hN) hb (norm_nonneg _) (by positivity))

/-- Uniform convergence on the intersection of any disk about one with the slit plane.
The set can approach the cut and the poles arbitrarily closely. -/
theorem tendstoUniformlyOn_logGammaEuler (R : ℝ) :
    TendstoUniformlyOn logGammaEuler logGamma atTop (slitPlane ∩ Metric.closedBall 1 R) := by
  have ht : Tendsto (fun N : ℕ => (R^2 + R/2) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, ht.eventually (Iio_mem_nhds hε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*R)] with N hN he hR
  intro s hs
  rw [dist_comm, dist_eq_norm]
  have hb : ‖s-1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs.2
  exact (norm_logGammaEuler_sub_le hN hs.1 hb (by linarith)).trans_lt he

end AnalyticNumberTheory.AnalyticTools.Gamma
