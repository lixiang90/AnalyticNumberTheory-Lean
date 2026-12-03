import AnalyticNumberTheory.DirichletSeries.PolylogHankel
import AnalyticNumberTheory.DirichletSeries.PolylogMellinParameter

/-! # Spatial holomorphy of the normalized polylogarithm contour -/

noncomputable section
open Set Complex Real Filter MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.DirichletSeries

private theorem disk_bounds {z : ℂ} {X : ℝ} (hX : PolylogHankelRadius z X) :
    ∃ d M : ℝ,0<d ∧ 0≤M ∧ ∀ w : ℂ,‖w‖≤Real.exp X →
      ‖Complex.exp (-w)‖≤M ∧ d≤‖1-z*Complex.exp (-w)‖ := by
  let f (w : ℂ) := ‖1-z*Complex.exp (-w)‖
  have hc : Continuous f := by dsimp [f];fun_prop
  have hK := isCompact_closedBall (0:ℂ) (Real.exp X)
  have hne : (Metric.closedBall (0:ℂ) (Real.exp X)).Nonempty := ⟨0,Metric.mem_closedBall_self (Real.exp_pos X).le⟩
  obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  refine ⟨f w,Real.exp (Real.exp X),norm_pos_iff.mpr (hX w (by simpa using hw)),(Real.exp_pos _).le,?_⟩
  intro v hv
  exact ⟨by rw [Complex.norm_exp,Real.exp_le_exp];exact (Complex.re_le_norm (-v)).trans (by simpa using hv),
    hmin (show v∈Metric.closedBall 0 (Real.exp X) by simpa using hv)⟩

/-- A pole-free radius at z remains admissible for every sufficiently nearby
parameter. A single contour can therefore be differentiated in a neighborhood. -/
theorem eventually_polylogHankelRadius {z : ℂ} {X : ℝ} (hX : PolylogHankelRadius z X) :
    ∀ᶠ y in 𝓝 z,PolylogHankelRadius y X := by
  obtain ⟨d,M,hd,hM,H⟩ := disk_bounds hX
  filter_upwards [Metric.ball_mem_nhds z (by positivity : 0<d/(2*(M+1)))] with y hy
  intro w hw
  have hb := H w hw
  exact norm_pos_iff.mp ((half_pos hd).trans_le (geometric_denominator_nearby hd hM hb.1 hb.2 hy))

private theorem differentiableAt_arc {z : ℂ} {X : ℝ} (hX : PolylogHankelRadius z X) (s : ℂ) :
    DifferentiableAt ℂ (fun y => hankelMellinArc (polylogMellinKernel y) s X) z := by
  let L (θ : ℝ) : ℂ := (X:ℂ)+θ*I
  let W (θ : ℝ) := Complex.exp (s*L θ)
  let U (θ : ℝ) := Complex.exp (-(Complex.exp (L θ)))
  have hL : Continuous L := by dsimp [L];fun_prop
  have hW : Continuous W := (continuous_const.mul hL).cexp
  have hU : Continuous U := hL.cexp.neg.cexp
  have hI : IntegrableOn (fun θ => ‖W θ‖*‖U θ‖) (Ioc (0:ℝ) (2*π)) :=
    (hW.norm.mul hU.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨d,M,hd,hM,H⟩ := disk_bounds hX
  have hsep (θ : ℝ) : ‖U θ‖≤M ∧ d≤‖1-z*U θ‖ := by
    apply H; simp [L,Complex.norm_exp]
  have h := (hasDerivAt_integral_geometricQuotient hW.measurable hU.measurable hI hd hM (Eventually.of_forall hsep)).differentiableAt.const_mul I
  simpa only [hankelMellinArc,intervalIntegral.integral_of_le (by positivity : 0≤2*π),polylogMellinKernel,W,U,L] using h

/-- For each fixed complex weight the normalized polylogarithm Hankel
integral is holomorphic everywhere off the real cut [1,∞). -/
theorem differentiableAt_polylogHankel_argument {z : ℂ} (hz : z∈polylogSlitPlane) (s : ℂ) :
    DifferentiableAt ℂ (polylogHankel s) z := by
  obtain ⟨X,hX⟩ := exists_polylogHankelRadius hz
  have h := ((differentiableAt_arc hX s).add ((differentiableAt_polylogMellinTail_argument
    (Real.exp_pos X) hz s).const_mul (Complex.exp (s*(2*π*I))-1))).div_const
      (2*π*I*Complex.exp ((π:ℂ)*s*I))
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_polylogSlitPlane.mem_nhds hz,eventually_polylogHankelRadius hX] with y hy hY
  exact polylogHankel_eq_of_radius hy hY s

end AnalyticNumberTheory.DirichletSeries
