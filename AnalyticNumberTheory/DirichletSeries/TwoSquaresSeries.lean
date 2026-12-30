import AnalyticNumberTheory.DivisorProblems.TwoSquares
import AnalyticNumberTheory.DirichletSeries.DirichletBeta
import AnalyticNumberTheory.DirichletSeries.MeanObstruction
import AnalyticNumberTheory.DirichletSeries.PowerDilation

/-! # The series of representations as a sum of two squares -/

noncomputable section
open Complex Filter AnalyticNumberTheory.DivisorProblems
open scoped Topology Asymptotics

namespace AnalyticNumberTheory.DirichletSeries

/-- Jacobi's divisor formula in terms of the complex character defining Dirichlet beta.
It counts ordered pairs of integers with signs, excluding the origin. -/
theorem repTwoSquares_eq_four_mul_sum_betaCharacter {n : ℕ} (hn : n ≠ 0) :
    (repTwoSquares n : ℂ) = 4 * ∑ d ∈ n.divisors, betaCharacter d := by
  simp_rw [betaCharacter_apply]
  exact_mod_cast repTwoSquares_eq_four_mul_sum_chi4 (Nat.one_le_iff_ne_zero.mpr hn)

/-- The Dirichlet series of representation numbers is four times ζ(s)β(s).
The coefficient at zero, which counts the origin, does not enter this series. -/
theorem LSeries_repTwoSquares {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (repTwoSquares n : ℂ)) s ∧
      LSeries (fun n => (repTwoSquares n : ℂ)) s =
        4 * riemannZeta s * dirichletBeta s := by
  let g (n : ℕ) := ∑ d ∈ n.divisors, betaCharacter d
  have he : ∀ {n : ℕ}, n ≠ 0 → (repTwoSquares n : ℂ) = ((4 : ℂ) • g) n :=
    fun hn => repTwoSquares_eq_four_mul_sum_betaCharacter hn
  obtain ⟨hg,hg'⟩ := LSeries_divisorSum hs (betaCharacter.LSeriesSummable_of_one_lt_re hs)
  rw [LSeriesSummable_congr s he,LSeries_congr he,LSeries_smul]
  refine ⟨hg.smul 4,?_⟩
  rw [show LSeries g s = _ from hg',dirichletBeta,
    DirichletCharacter.LFunction_eq_LSeries betaCharacter hs,mul_assoc]

/-- The Gauss circle estimate gives the nonzero mean π for the
representation numbers. The origin contributes only 1/x. -/
theorem tendsto_repTwoSquares_mean :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (repTwoSquares n : ℝ)) / x)
      atTop (𝓝 Real.pi) := by
  have hroot : Real.sqrt =o[atTop] (fun x : ℝ => x) := by
    rw [Asymptotics.isLittleO_iff_tendsto (by simp)]
    apply (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (Real.sqrt x)⁻¹ = Real.sqrt x / x
    rw [eq_div_iff hx.ne']
    exact (congrArg ((Real.sqrt x)⁻¹ * ·) (Real.mul_self_sqrt hx.le).symm).trans
      (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hx).ne' _)
  have herr := (gaussCircleError_isBigO_sqrt.trans_isLittleO hroot).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => (1 : ℝ)/x) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h := (herr.sub h1).add_const Real.pi
  rw [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [gaussCircleError]
  rw [gaussCircleCount_eq_one_add_sum_repTwoSquares hx.le]
  field_simp
  ring

/-- Ordered convergence holds precisely in Re(s) > 1. The nonzero mean
rules out cancellation on every point of the boundary. -/
theorem dirichletConvergesAt_repTwoSquares_iff {s : ℂ} :
    DirichletConvergesAt (fun n => (repTwoSquares n : ℂ)) s ↔ 1 < s.re := by
  refine ⟨fun h => one_lt_re_of_tendsto_coeffPartialSum_div
    (ofReal_ne_zero.mpr Real.pi_ne_zero) ?_ h,
    fun hs => (LSeries_repTwoSquares hs).1.dirichletConvergesAt⟩
  simpa only [coeffPartialSum,Function.comp_def,ofReal_div,ofReal_sum,ofReal_natCast] using
    (Complex.continuous_ofReal.tendsto Real.pi).comp tendsto_repTwoSquares_mean

/-- The representation number series has the same exact absolute convergence domain. -/
theorem LSeriesSummable_repTwoSquares_iff {s : ℂ} :
    LSeriesSummable (fun n => (repTwoSquares n : ℂ)) s ↔ 1 < s.re :=
  ⟨fun h => dirichletConvergesAt_repTwoSquares_iff.mp h.dirichletConvergesAt,
    fun hs => (LSeries_repTwoSquares hs).1⟩

end AnalyticNumberTheory.DirichletSeries
