import AnalyticNumberTheory.AnalyticTools.Summation.OrderedPeriodization
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Uniform convergence of lattice sums on compact sets of shifts -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

variable {f g h : ℝ → ℂ} {L R : ℂ}

/-- Differentiation of a finite sum of translates with respect to the shift. -/
theorem hasDerivAt_latticePartialSum (hf : ∀ t, HasDerivAt f (g t) t) (p : ℤ × ℤ) (x : ℝ) :
    HasDerivAt (latticePartialSum f p) (latticePartialSum g p x) x :=
  HasDerivAt.fun_sum (A := fun n : ℤ => fun t : ℝ => f (n+t))
    (A' := fun n : ℤ => g (n+x)) fun n _ => (hf _).comp_const_add (n : ℝ) x

/-- With an integrable derivative, increments of the shifted samples admit
a single summable majorant throughout a unit interval. -/
theorem summable_bound_lattice_increments (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) (y : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ n : ℤ, ∀ x ∈ Icc y (y+1), ‖g (n+x) - g (n+y)‖ ≤ u n := by
  refine ⟨_, (hi.norm.hasSum_intervalIntegral y).summable, ?_⟩
  intro n x hx
  have hle : (n:ℝ)+y ≤ n+x := by linarith [hx.1]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hc.intervalIntegrable (n+y) (n+x))]
  exact (intervalIntegral.norm_integral_le_integral_norm hle).trans
    (intervalIntegral.integral_mono_interval (by linarith) hle (by linarith [hx.2])
      (ae_of_all _ fun _ => norm_nonneg _) (hc.norm.intervalIntegrable _ _))

/-- Independent-cutoff convergence at the left endpoint and an integrable
derivative give uniform convergence on the whole unit interval. -/
theorem tendstoUniformlyOn_latticePartialSum_of_anchor (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) (hi : Integrable h) (y : ℝ) {v : ℂ}
    (hy : Tendsto (fun p => latticePartialSum g p y) (atBot ×ˢ atTop) (𝓝 v)) :
    TendstoUniformlyOn (latticePartialSum g) (orderedPeriodization g)
      (atBot ×ˢ atTop) (Icc y (y+1)) := by
  obtain ⟨u, hu, hbound⟩ := summable_bound_lattice_increments hg hc hi y
  let F (n : ℤ) (x : ℝ) := g (n+x) - g (n+y)
  have ht := tendstoUniformlyOn_tsum (f := F) hu hbound
  have hU : TendstoUniformlyOn (fun p : ℤ × ℤ => fun x => ∑ n ∈ Finset.Ioc p.1 p.2, F n x)
      (fun x => ∑' n, F n x) (atBot ×ˢ atTop) (Icc y (y+1)) :=
    fun s hs => Finset.tendsto_Ioc_atBot_prod_atTop.eventually (ht s hs)
  have hV : TendstoUniformlyOn (fun p _ => latticePartialSum g p y) (fun _ => v)
      (atBot ×ˢ atTop) (Icc y (y+1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with p hp
    exact fun _ _ => (dist_comm _ _).trans_lt hp
  have hW : TendstoUniformlyOn (latticePartialSum g) (fun x => (∑' n, F n x) + v)
      (atBot ×ˢ atTop) (Icc y (y+1)) := by
    refine (hU.add hV).congr (Eventually.of_forall fun p x _ => ?_)
    simp [F, latticePartialSum, Finset.sum_sub_distrib]
  exact hW.congr_right fun _ hx => (hW.tendsto_at hx).limUnder_eq.symm

private theorem locallyUniform_lattice_of_unit {F : ℝ → ℂ}
    (H : ∀ y : ℝ, TendstoUniformlyOn (latticePartialSum F) (orderedPeriodization F)
      (atBot ×ˢ atTop) (Icc y (y+1))) :
    TendstoLocallyUniformly (latticePartialSum F) (orderedPeriodization F) (atBot ×ˢ atTop) :=
  tendstoLocallyUniformly_of_forall_exists_nhds fun x =>
    ⟨_, Icc_mem_nhds (by linarith : x-1/2 < x) (by linarith : x < x-1/2+1), H _⟩

/-- Local uniform convergence of the derivative sums as both cutoffs diverge. -/
theorem tendstoLocallyUniformly_lattice_derivative (H : ImproperFourierHypotheses f g h L R) :
    TendstoLocallyUniformly (latticePartialSum g) (orderedPeriodization g) (atBot ×ˢ atTop) :=
  locallyUniform_lattice_of_unit fun y =>
    tendstoUniformlyOn_latticePartialSum_of_anchor H.second H.continuous H.integrable y
      (tendsto_orderedPeriodization_derivative H y)

/-- The derivative sums converge uniformly for shifts in any compact set. -/
theorem tendstoUniformlyOn_lattice_derivative (H : ImproperFourierHypotheses f g h L R)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (latticePartialSum g) (orderedPeriodization g) (atBot ×ˢ atTop) K :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp
    (tendstoLocallyUniformly_lattice_derivative H) K hK

/-- The shifted sum of the derivative is a continuous function. -/
theorem continuous_orderedPeriodization_derivative (H : ImproperFourierHypotheses f g h L R) :
    Continuous (orderedPeriodization g) :=
  (tendstoLocallyUniformly_lattice_derivative H).continuous
    (Eventually.of_forall fun p => continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_latticePartialSum H.second p x).continuousAt).frequently

/-- Differentiation commutes with ordered periodization, even without
absolute integrability of the original function. -/
theorem hasDerivAt_orderedPeriodization (H : ImproperFourierHypotheses f g h L R) (x : ℝ) :
    HasDerivAt (orderedPeriodization f) (orderedPeriodization g x) x := by
  have hu := tendstoUniformlyOn_lattice_derivative H
    (isCompact_Icc (a := x-1) (b := x+1))
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hu.mono Ioo_subset_Icc_self)
    (Eventually.of_forall fun p t _ => hasDerivAt_latticePartialSum H.first p t)
    (fun t _ => tendsto_orderedPeriodization H t) ⟨by linarith, by linarith⟩

/-- Ordered periodization is continuously differentiable. -/
theorem contDiff_orderedPeriodization (H : ImproperFourierHypotheses f g h L R) :
    ContDiff ℝ 1 (orderedPeriodization f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_orderedPeriodization H x).differentiableAt, ?_⟩
  rw [show deriv (orderedPeriodization f) = orderedPeriodization g from
    funext fun x => (hasDerivAt_orderedPeriodization H x).deriv]
  exact continuous_orderedPeriodization_derivative H

private theorem uniform_lattice_unit (H : ImproperFourierHypotheses f g h L R) (y : ℝ) :
    TendstoUniformlyOn (latticePartialSum f) (orderedPeriodization f)
      (atBot ×ˢ atTop) (Icc y (y+1)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := tendstoUniformlyOn_lattice_derivative H
    (isCompact_Icc (a := y) (b := y+1))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (tendsto_orderedPeriodization H y) (ε/2) (half_pos hε)]
    with p hd hy
  let F := orderedPeriodization f - latticePartialSum f p
  let G := orderedPeriodization g - latticePartialSum g p
  have hF : ∀ x ∈ Icc y (y+1), HasDerivWithinAt F (G x) (Icc y (y+1)) x :=
    fun x _ => ((hasDerivAt_orderedPeriodization H x).sub
      (hasDerivAt_latticePartialSum H.first p x)).hasDerivWithinAt
  have hG : ∀ x ∈ Icc y (y+1), ‖G x‖ ≤ ε/2 := by
    intro x hx
    rw [← show orderedPeriodization g x - latticePartialSum g p x = G x from rfl, ← dist_eq_norm]
    exact (hd x hx).le
  intro x hx
  have hxy : ‖x-y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hG
    (convex_Icc _ _) (left_mem_Icc.mpr (by linarith)) hx
  have h₀ : ‖F y‖ < ε/2 := by
    rw [dist_comm, dist_eq_norm] at hy
    exact hy
  rw [dist_eq_norm]
  refine (norm_le_norm_sub_add (F x) (F y)).trans_lt ?_
  linarith [hb.trans (mul_le_mul_of_nonneg_left hxy (half_pos hε).le)]

/-- The two-ended partial sums converge locally uniformly in the shift.
The mean value inequality transfers the derivative estimate to the sums. -/
theorem tendstoLocallyUniformly_lattice (H : ImproperFourierHypotheses f g h L R) :
    TendstoLocallyUniformly (latticePartialSum f) (orderedPeriodization f) (atBot ×ˢ atTop) :=
  locallyUniform_lattice_of_unit (uniform_lattice_unit H)

/-- Uniform convergence of the spatial sums on any compact set of shifts. -/
theorem tendstoUniformlyOn_lattice (H : ImproperFourierHypotheses f g h L R)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (latticePartialSum f) (orderedPeriodization f) (atBot ×ˢ atTop) K :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp (tendstoLocallyUniformly_lattice H) K hK

end AnalyticNumberTheory.AnalyticTools.Summation
