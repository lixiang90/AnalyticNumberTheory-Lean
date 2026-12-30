import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LocalResidue
import Mathlib.Analysis.Calculus.LogDeriv

/-! # Linearity of residues and the signed order of a meromorphic germ -/

noncomputable section
open Complex Metric Set Filter
open scoped Topology

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

variable {f g : ℂ → ℂ} {p : ℂ}

/-- A meromorphic germ is integrable on all sufficiently small positive circles. -/
theorem eventually_circleIntegrable_of_meromorphicAt (hf : MeromorphicAt f p) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), CircleIntegrable f p R := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hf.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with R hR hlt
  change 0 < R at hR
  apply ContinuousOn.circleIntegrable hR.le
  intro z hz
  have ha : AnalyticAt ℂ f z := hd ⟨closedBall_subset_ball hlt (sphere_subset_closedBall hz),
    ne_of_mem_sphere hz hR.ne'⟩
  exact ha.continuousAt.continuousWithinAt

/-- Additivity allows cancellation among the principal parts of two germs. -/
theorem residueAt_add (hf : MeromorphicAt f p) (hg : MeromorphicAt g p) :
    residueAt (fun z => f z + g z) p = residueAt f p + residueAt g p := by
  obtain ⟨R, h, h₁, h₂, hi, hj⟩ := ((eventually_circleIntegral_eq_residueAt (hf.add hg)).and
    ((eventually_circleIntegral_eq_residueAt hf).and
    ((eventually_circleIntegral_eq_residueAt hg).and
    ((eventually_circleIntegrable_of_meromorphicAt hf).and
      (eventually_circleIntegrable_of_meromorphicAt hg))))).exists
  change (∮ z in C(p, R), f z + g z) / _ = residueAt (fun z => f z + g z) p at h
  rw [← h, circleIntegral.integral_add hi hj, add_div, h₁, h₂]

/-- Scalar multiplication commutes with the residue. -/
theorem residueAt_const_mul (c : ℂ) (hf : MeromorphicAt f p) :
    residueAt (fun z => c * f z) p = c * residueAt f p := by
  obtain ⟨R, h, he⟩ := ((eventually_circleIntegral_eq_residueAt
    ((MeromorphicAt.const c p).mul hf)).and (eventually_circleIntegral_eq_residueAt hf)).exists
  change (∮ z in C(p, R), c * f z) / _ = residueAt (fun z => c * f z) p at h
  rw [← h, circleIntegral.integral_const_mul, mul_div_assoc, he]

/-- Subtraction of principal parts subtracts the residues. -/
theorem residueAt_sub (hf : MeromorphicAt f p) (hg : MeromorphicAt g p) :
    residueAt (fun z => f z - g z) p = residueAt f p - residueAt g p := by
  have h := residueAt_add hf (g := fun z => -1 * g z) ((MeromorphicAt.const (-1 : ℂ) p).mul hg)
  rw [residueAt_const_mul _ hg] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

/-- A logarithmic derivative has a simple principal part with signed
multiplicity, including negative multiplicities at poles. -/
theorem hasSimplePrincipalPartAt_meromorphic_logDeriv {m : ℤ} (hf : MeromorphicAt f p)
    (hm : meromorphicOrderAt f p = m) :
    HasSimplePrincipalPartAt (logDeriv f) p (m : ℂ) := by
  obtain ⟨u, hu, hu₀, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have he' : ∀ᶠ z in 𝓝[≠] p, f =ᶠ[𝓝 z] (fun w : ℂ => (w-p)^m) * u := by
    apply (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_compl_singleton).mpr
    simpa only [Pi.mul_apply, smul_eq_mul] using he
  refine ⟨logDeriv u, hu.deriv.div hu hu₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he', hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne hu₀).filter_mono nhdsWithin_le_nhds] with z hz hez huz hn
  change z ≠ p at hz
  have hne := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => (w-p)^m) z :=
    (differentiableAt_id.sub_const p).zpow (.inl hne)
  rw [(logDeriv_congr_nhds hez).eq_of_nhds, logDeriv_mul (f := fun w : ℂ => (w-p)^m)
    (g := u) z (zpow_ne_zero m hne) hn hd huz.differentiableAt,
    logDeriv_fun_zpow (f := fun w : ℂ => w-p) (by fun_prop), logDeriv_apply,
    show deriv (fun w : ℂ => w-p) z = 1 from ((hasDerivAt_id z).sub_const p).deriv]
  ring

/-- Logarithmic differentiation counts zeros positively and poles negatively. -/
theorem residueAt_logDeriv {m : ℤ} (hf : MeromorphicAt f p) (hm : meromorphicOrderAt f p = m) :
    residueAt (logDeriv f) p = (m : ℂ) :=
  (hasSimplePrincipalPartAt_meromorphic_logDeriv hf hm).residueAt_eq

/-- Weighted argument principle for a meromorphic function, with zeros
and poles in the same finite list. The weight need only be analytic near
the rectangle, not on the whole plane. -/
theorem rectangleBoundary_signed_argument {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (Z : Finset ℂ) (m : ℂ → ℤ) (hZ : ∀ p ∈ Z, p.re ∈ Ioo a b ∧ p.im ∈ Ioo c d)
    (hf : ∀ z ∈ Icc a b ×ℂ Icc c d, z ∉ Z → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hp : ∀ p ∈ Z, MeromorphicAt f p ∧ meromorphicOrderAt f p = m p)
    (hg : ∀ z ∈ Icc a b ×ℂ Icc c d, AnalyticAt ℂ g z) :
    rectangleBoundary (fun z => logDeriv f z * g z) ⟨a,c⟩ ⟨b,d⟩ =
      2*Real.pi*I*∑ p ∈ Z, (m p : ℂ)*g p := by
  apply rectangleBoundary_eq_sum_simpleResidues hab hcd Z _ hZ
  · intro z hz hn
    obtain ⟨ha, hne⟩ := hf z hz hn
    have hd : AnalyticAt ℂ (logDeriv f) z := ha.deriv.div ha hne
    exact (hd.mul (hg z hz)).differentiableAt
  · intro p h
    obtain ⟨h₁, h₂⟩ := hZ p h
    exact (hasSimplePrincipalPartAt_meromorphic_logDeriv (hp p h).1 (hp p h).2).mul_analytic
      (hg p ⟨Ioo_subset_Icc_self h₁, Ioo_subset_Icc_self h₂⟩)

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
