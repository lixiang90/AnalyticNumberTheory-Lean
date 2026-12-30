import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleResidues
import Mathlib.Analysis.Meromorphic.Order

/-! # Local residues by integration on small circles

An isolated meromorphic singularity has a constant normalized integral
on all sufficiently small circles. The definition does not choose an
order of pole or a particular analytic numerator.
-/

noncomputable section
open Complex Set Metric Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {p r : ℂ} {f g h : ℂ → ℂ}

/-- Residue at p, defined via positively oriented circles shrinking to p.
For meromorphic germs the normalized integral is eventually constant. -/
def residueAt (f : ℂ → ℂ) (p : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun R => (∮ z in C(p, R), f z) / (2*Real.pi*I)

private theorem eventually_eq_sphere (he : f =ᶠ[𝓝[≠] p] g) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), EqOn f g (sphere p R) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp he
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with R hR hlt
  change 0 < R at hR
  intro z hz
  exact hd ⟨closedBall_subset_ball hlt (sphere_subset_closedBall hz),
    ne_of_mem_sphere hz hR.ne'⟩

/-- Values at the center and outside a small punctured neighborhood do not
affect the residue. -/
theorem residueAt_congr (he : f =ᶠ[𝓝[≠] p] g) : residueAt f p = residueAt g p := by
  unfold residueAt
  exact congrArg Filter.lim (Filter.map_congr (by
    filter_upwards [self_mem_nhdsWithin, eventually_eq_sphere he] with R hR h
    rw [circleIntegral.integral_congr (show 0 < R from hR).le h]))

private theorem eventually_diff_closedBall (hg : AnalyticAt ℂ g p) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ g (closedBall p R) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hδ)] with R hlt
  exact fun _ hz => (show AnalyticAt ℂ g _ from
    hd (closedBall_subset_ball hlt hz)).differentiableAt.differentiableWithinAt

/-- A local quotient with pole order at most k+1 may have an additional
analytic summand. Its normalized integral on every sufficiently small circle
is the kth Taylor coefficient of the numerator. -/
theorem eventually_circleIntegral_principalPart (k : ℕ)
    (hg : AnalyticAt ℂ g p) (hh : AnalyticAt ℂ h p)
    (he : f =ᶠ[𝓝[≠] p] fun z => g z / (z-p)^(k+1) + h z) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), (∮ z in C(p, R), f z) / (2*Real.pi*I) =
      iteratedDeriv k g p / (k.factorial : ℂ) := by
  filter_upwards [self_mem_nhdsWithin, eventually_eq_sphere he, eventually_diff_closedBall hg,
    eventually_diff_closedBall hh] with R hR hfg hgd hhd
  change 0 < R at hR
  have hq : ContinuousOn (fun z => g z / (z-p)^(k+1)) (sphere p R) :=
    (hgd.continuousOn.mono sphere_subset_closedBall).div (by fun_prop)
      (fun _ hz => pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_sphere hz hR.ne')))
  have hzero := (hhd.diffContOnCl_ball (Subset.refl _)).circleIntegral_eq_zero hR.le
  rw [circleIntegral.integral_congr hR.le hfg, circleIntegral.integral_add
    (hq.circleIntegrable hR.le) ((hhd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le),
    hzero, add_zero]
  have hc := hgd.circleIntegral_one_div_sub_center_pow_smul hR k
  simp only [smul_eq_mul, one_div, ← div_eq_inv_mul] at hc
  rw [hc]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Higher-order residue formula, with an optional analytic summand. -/
theorem residueAt_of_principalPart (k : ℕ) (hg : AnalyticAt ℂ g p) (hh : AnalyticAt ℂ h p)
    (he : f =ᶠ[𝓝[≠] p] fun z => g z / (z-p)^(k+1) + h z) :
    residueAt f p = iteratedDeriv k g p / (k.factorial : ℂ) :=
  (tendsto_const_nhds.congr' (EventuallyEq.symm
    (eventually_circleIntegral_principalPart k hg hh he))).limUnder_eq

/-- Local quotient formula for a pole of order at most k+1. -/
theorem residueAt_of_div_pow (k : ℕ) (hg : AnalyticAt ℂ g p)
    (he : f =ᶠ[𝓝[≠] p] fun z => g z / (z-p)^(k+1)) :
    residueAt f p = iteratedDeriv k g p / (k.factorial : ℂ) :=
  residueAt_of_principalPart k hg (analyticAt_const (v := (0 : ℂ))) (by simpa using he)

/-- The circular definition recovers the coefficient in a simple principal part. -/
theorem HasSimplePrincipalPartAt.residueAt_eq (hf : HasSimplePrincipalPartAt f p r) :
    residueAt f p = r := by
  obtain ⟨u, hu, he⟩ := hf
  simpa using residueAt_of_principalPart (f := f) 0 (analyticAt_const (v := r)) hu (by simpa using he)

/-- A removable singularity has residue zero, regardless of its assigned value. -/
theorem residueAt_eq_zero_of_analytic (hg : AnalyticAt ℂ g p) (he : f =ᶠ[𝓝[≠] p] g) :
    residueAt f p = 0 :=
  HasSimplePrincipalPartAt.residueAt_eq ⟨g, hg, by simpa using he⟩

/-- A meromorphic germ admits an analytic numerator with a positive
denominator exponent, even if the germ happens to be regular. -/
theorem exists_poleNumerator (hf : MeromorphicAt f p) :
    ∃ (k : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g p ∧
      f =ᶠ[𝓝[≠] p] fun z => g z / (z-p)^(k+1) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, fun z => (z-p)^n * f z * (z-p), ?_, ?_⟩
  · simp only [smul_eq_mul] at hn
    exact hn.fun_mul (by fun_prop)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ p at hz
  have hne := sub_ne_zero.mpr hz
  rw [pow_succ, eq_div_iff (mul_ne_zero (pow_ne_zero _ hne) hne)]
  ring

/-- For a meromorphic germ every sufficiently small positive circle computes
the residue exactly. -/
theorem eventually_circleIntegral_eq_residueAt (hf : MeromorphicAt f p) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), (∮ z in C(p, R), f z) / (2*Real.pi*I) = residueAt f p := by
  obtain ⟨k, g, hg, he⟩ := exists_poleNumerator hf
  rw [residueAt_of_div_pow k hg he]
  exact eventually_circleIntegral_principalPart k hg (analyticAt_const (v := (0 : ℂ)))
    (by simpa using he)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
