import AnalyticNumberTheory.DirichletSeries.UnitCircleTwists
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFourier
import AnalyticNumberTheory.ExponentialSums.LinearAndWeyl

/-! # The natural-order Dirichlet series for periodic zeta on the right half-plane -/

noncomputable section
open Set Finset Real Complex Filter HurwitzZeta
open scoped Topology
open AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.RiemannZeta

private theorem ratio_ne_one {a : ℝ} (ha : (a:UnitAddCircle)≠0) : e a≠1 := by
  apply (e_ne_one_iff a).mpr
  intro m hm;apply ha
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨m,by simpa using hm.symm⟩

/-- Exact match between ordinary positive-index Dirichlet partial sums and the
positive Fourier terms of the periodic zeta function. -/
theorem periodicZeta_partialSum (a : ℝ) (s : ℂ) (N : ℕ) :
    dirichletPartialSum (fun n => (e a)^n) s N=∑ n∈range N,hurwitzTwistedTerm a s n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dirichletPartialSum_succ,sum_range_succ,ih]
    congr 1
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero N),e,←Complex.exp_nat_mul,hurwitzTwistedTerm]
    push_cast;congr 2;ring

/-- For a nonintegral real shift the ordered Dirichlet sum agrees with
periodic zeta throughout Re s > 0. -/
theorem dirichletSum_eq_expZeta {a : ℝ} (ha : (a:UnitAddCircle)≠0) {s : ℂ} (hs : 0<s.re) :
    dirichletSum (fun n => (e a)^n) s=expZeta a s := by
  have hab := abscissaOfConvergence_unitTwist (norm_e a) (ratio_ne_one ha)
  let U := {z : ℂ | 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL : AnalyticOnNhd ℂ (dirichletSum (fun n => (e a)^n)) U :=
    (dirichletSum_analyticOnNhd _).mono fun z (hz : 0<z.re) => by
      change abscissaOfConvergence _ < (z.re:EReal);rwa [hab,EReal.coe_pos]
  have hR : AnalyticOnNhd ℂ (expZeta a) U :=
    (show DifferentiableOn ℂ (expZeta a) U from fun z _ =>
      (differentiableAt_expZeta (a:UnitAddCircle) z (Or.inr ha)).differentiableWithinAt).analyticOnNhd hU
  have ho : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hn : dirichletSum (fun n => (e a)^n) =ᶠ[𝓝 (2:ℂ)] expZeta a := by
    apply eventually_of_mem (ho.mem_nhds (show 1<(2:ℂ).re by norm_num))
    intro z hz
    have h := ((LSeriesSummable_unitTwist_iff (norm_e a) z).mpr hz).dirichletConvergesAt.tendsto
    exact tendsto_nhds_unique h ((hasSum_hurwitzTwistedTerm a hz).tendsto_sum_nat.congr
      (fun N => (periodicZeta_partialSum a z N).symm))
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re;norm_num) hn hs

/-- Local uniform convergence of the positive-index Fourier Dirichlet series
on the whole open right half-plane for nonintegral a. -/
theorem tendstoLocallyUniformlyOn_periodicZeta {a : ℝ} (ha : (a:UnitAddCircle)≠0) :
    TendstoLocallyUniformlyOn (fun N s => ∑ n∈range N,hurwitzTwistedTerm a s n)
      (expZeta a) atTop {s : ℂ | 0<s.re} := by
  have h := tendstoLocallyUniformlyOn_dirichletPartialSum (fun n => (e a)^n)
  simp_rw [periodicZeta_partialSum] at h
  exact (h.mono (s':={s : ℂ | 0<s.re}) (fun ⦃s⦄ (hs : 0<s.re) => by
    change abscissaOfConvergence _ < (s.re:EReal)
    rwa [abscissaOfConvergence_unitTwist (norm_e a) (ratio_ne_one ha),EReal.coe_pos])).congr_right
    (fun _ hs => dirichletSum_eq_expZeta ha hs)

/-- Truncation after N positive integers, with the loss at an integral shift
visible in the denominator. -/
theorem norm_expZeta_sub_partialSum_le {a : ℝ} (ha : (a:UnitAddCircle)≠0) {s : ℂ} (hs : 0<s.re) (N : ℕ) :
    ‖expZeta a s-∑ n∈range N,hurwitzTwistedTerm a s n‖≤
      (2/‖e a-1‖)*(‖s‖/s.re)*((N+1:ℕ):ℝ)^(-s.re) := by
  rw [←dirichletSum_eq_expZeta ha hs,←periodicZeta_partialSum]
  exact norm_unitTwist_sum_sub_partialSum_le (norm_e a) (ratio_ne_one ha) hs N

end AnalyticNumberTheory.RiemannZeta
