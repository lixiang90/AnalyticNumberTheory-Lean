import AnalyticNumberTheory.DirichletSeries.PolylogSlitPlane
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaConvergence
import AnalyticNumberTheory.AdditiveNumberTheory.LinearPhaseIntegral

/-! # Periodic zeta as the polylogarithm on a nontrivial unit circle arc -/

noncomputable section
open Complex Real Filter Set HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.ExponentialSums
namespace AnalyticNumberTheory.RiemannZeta

/-- A nontrivial unit-circle character value belongs to the slit domain of
the polylogarithm. -/
theorem additivePhase_mem_polylogSlitPlane {a : ℝ} (ha : (a:UnitAddCircle)≠0) : e a∈polylogSlitPlane := by
  have hn : e a≠1 := (e_ne_one_iff a).mpr (fun m hm => ha ((AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
    ⟨m,by simpa using hm.symm⟩))
  by_contra h
  change ¬((e a).re<1 ∨ (e a).im≠0) at h
  push_neg at h
  have hr := (Complex.re_le_norm (e a)).trans_eq (norm_e a)
  exact hn (Complex.ext (le_antisymm hr h.1) (by simpa using h.2))

private theorem mellin_phase {a : ℝ} {s : ℂ} (hs : 1<s.re) :
    mellin (fun t : ℝ => polylogMellinKernel (e a) t) s=Complex.Gamma s*expZeta a s := by
  have hsum : Summable (fun n : ℕ => ‖(e a)^(n+1)‖/((n+1:ℕ):ℝ)^s.re) := by
    simpa only [norm_pow,norm_e,one_pow] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have h := mellin_tsum_exp_neg_mul_eq (a:=fun n : ℕ => (e a)^(n+1)) (p:=fun n : ℕ => ((n+1:ℕ):ℝ))
    (fun n => Or.inr (by positivity)) (zero_lt_one.trans hs)
    (fun _ ht => hasSum_polylogMellinKernel (norm_e a).le ht) hsum
  rw [h,←(hasSum_hurwitzTwistedTerm a hs).tsum_eq]
  congr 1
  apply tsum_congr
  intro n
  rw [e,←Complex.exp_nat_mul,hurwitzTwistedTerm]
  push_cast
  ring_nf

/-- Identification of the continued polylogarithm with periodic zeta at every
complex weight for a nonintegral real frequency. -/
theorem expZeta_eq_polylogContinuation {a : ℝ} (ha : (a:UnitAddCircle)≠0) (s : ℂ) :
    expZeta a s=polylogContinuation s (e a) := by
  apply congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    ((differentiable_expZeta_of_ne_zero ha).differentiableOn.analyticOnNhd isOpen_univ)
    ((differentiable_polylogContinuation_weight (additivePhase_mem_polylogSlitPlane ha)).differentiableOn.analyticOnNhd isOpen_univ)
    (z₀:=(2:ℂ)) ?_) s
  filter_upwards [(isOpen_lt (continuous_const (y:=(1:ℝ))) Complex.continuous_re).mem_nhds
    (show 1<(2:ℂ).re by norm_num)] with w hw
  have hp := zero_lt_one.trans (show 1<w.re from hw)
  rw [polylogContinuation_eq_mellin hp,mellin_phase hw,mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos hp)]

/-- Principal-logarithm value of the ordered harmonic twist at all
nonintegral real frequencies. -/
theorem expZeta_one_eq_neg_log {a : ℝ} (ha : (a:UnitAddCircle)≠0) :
    expZeta a 1= -Complex.log (1-e a) := by
  rw [expZeta_eq_polylogContinuation ha,polylogContinuation_one_weight (additivePhase_mem_polylogSlitPlane ha)]

/-- At zero the value is the boundary continuation of the geometric sum. -/
theorem expZeta_zero_eq_geometric {a : ℝ} (ha : (a:UnitAddCircle)≠0) :
    expZeta a 0=e a/(1-e a) := by
  rw [expZeta_eq_polylogContinuation ha,polylogContinuation_zero_weight (additivePhase_mem_polylogSlitPlane ha)]

/-- Differentiating periodic zeta with respect to the real frequency lowers
the complex weight and multiplies by 2πi. -/
theorem hasDerivAt_expZeta_frequency {a : ℝ} (ha : (a:UnitAddCircle)≠0) (s : ℂ) :
    HasDerivAt (fun x : ℝ => expZeta (x:UnitAddCircle) s) (2*π*I*expZeta a (s-1)) a := by
  have he : HasDerivAt e (2*π*I*e a) a := AnalyticNumberTheory.AdditiveNumberTheory.hasDerivAt_e _
  have hD := ((differentiableOn_polylogContinuation_argument s).differentiableAt
    (isOpen_polylogSlitPlane.mem_nhds (additivePhase_mem_polylogSlitPlane ha))).hasDerivAt.comp a he
  have hc : Continuous (fun x : ℝ => (x:UnitAddCircle)) := by fun_prop
  apply (hD.congr_of_eventuallyEq ((hc.continuousAt.eventually_ne ha).mono fun x hx => expZeta_eq_polylogContinuation hx s)).congr_deriv
  rw [expZeta_eq_polylogContinuation ha,polylogContinuation_weight_sub_one s (additivePhase_mem_polylogSlitPlane ha)]
  ring

end AnalyticNumberTheory.RiemannZeta
