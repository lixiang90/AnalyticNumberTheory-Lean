import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LocalResidue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Local residues of a Perron integrand -/

noncomputable section
open Complex Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletSeries

variable {F g : ℂ → ℂ} {x : ℝ} {p r : ℂ}

/-- The Perron integrand associated to a continuation F in the integration
variable. For a shifted series F(s) continues A(s₀+s). -/
def perronIntegrand (F : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ := F s * (x : ℂ)^s / s

private theorem analyticAt_scale (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => (x : ℂ)^w) s :=
  (differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s

/-- Meromorphy passes through the Perron kernel even at the origin. -/
theorem meromorphicAt_perronIntegrand (hx : 0 < x) (hF : MeromorphicAt F p) :
    MeromorphicAt (perronIntegrand F x) p :=
  (hF.mul (analyticAt_scale hx p).meromorphicAt).div analyticAt_id.meromorphicAt

/-- The kernel introduces no singularities outside the origin. -/
theorem analyticAt_perronIntegrand (hx : 0 < x) (hF : AnalyticAt ℂ F p) (hp : p ≠ 0) :
    AnalyticAt ℂ (perronIntegrand F x) p :=
  (hF.mul (analyticAt_scale hx p)).div analyticAt_id hp

/-- Crossing zero adds the value of the continuation at zero if it is analytic there. -/
theorem residueAt_perron_zero (hx : 0 < x) (hF : AnalyticAt ℂ F 0) :
    residueAt (perronIntegrand F x) 0 = F 0 := by
  have h := hasSimplePrincipalPartAt_div_sub (hF.fun_mul (analyticAt_scale hx 0))
  unfold perronIntegrand
  simpa only [sub_zero, cpow_zero, mul_one] using h.residueAt_eq

/-- A simple pole at a nonzero point contributes r x^p/p. -/
theorem residueAt_perron_simple (hx : 0 < x) (hp : p ≠ 0)
    (hF : HasSimplePrincipalPartAt F p r) :
    residueAt (perronIntegrand F x) p = r * (x : ℂ)^p / p := by
  have hg : AnalyticAt ℂ (fun s : ℂ => (x : ℂ)^s / s) p :=
    (analyticAt_scale hx p).div analyticAt_id hp
  unfold perronIntegrand
  simpa only [mul_div_assoc] using (hF.mul_analytic hg).residueAt_eq

/-- At a nonzero pole of order at most k+1 take the kth Taylor coefficient
of g(s) x^s / s. Only the germ of the numerator is needed. -/
theorem residueAt_perron_pole (k : ℕ) (hx : 0 < x) (hp : p ≠ 0)
    (hg : AnalyticAt ℂ g p) (he : F =ᶠ[𝓝[≠] p] fun s => g s / (s-p)^(k+1)) :
    residueAt (perronIntegrand F x) p =
      iteratedDeriv k (perronIntegrand g x) p / (k.factorial : ℂ) := by
  apply residueAt_of_div_pow k (analyticAt_perronIntegrand hx hg hp)
  filter_upwards [he] with s hs
  simp only [perronIntegrand, hs, div_eq_mul_inv]
  ring

/-- If F already has denominator s^k at the origin, the additional Perron
factor changes the derivative index to k. -/
theorem residueAt_perron_zero_pole (k : ℕ) (hx : 0 < x) (hg : AnalyticAt ℂ g 0)
    (he : F =ᶠ[𝓝[≠] 0] fun s => g s / s^k) :
    residueAt (perronIntegrand F x) 0 =
      iteratedDeriv k (fun s => g s * (x : ℂ)^s) 0 / (k.factorial : ℂ) := by
  apply residueAt_of_div_pow k (hg.fun_mul (analyticAt_scale hx 0))
  filter_upwards [he] with s hs
  rw [perronIntegrand, hs, sub_zero, pow_succ, div_mul_eq_mul_div, div_div]

/-- A double pole away from zero gives a logarithm and a correction
from differentiating the Perron denominator. -/
theorem residueAt_perron_double (hx : 0 < x) (hp : p ≠ 0) (hg : AnalyticAt ℂ g p)
    (he : F =ᶠ[𝓝[≠] p] fun s => g s / (s-p)^2) :
    residueAt (perronIntegrand F x) p =
      (x : ℂ)^p / p * (deriv g p + g p * ((Real.log x : ℂ) - 1/p)) := by
  have hd := (hg.differentiableAt.hasDerivAt.fun_mul ((hasDerivAt_id p).const_cpow
    (.inl (ofReal_ne_zero.mpr hx.ne')))).fun_div (hasDerivAt_id p) hp
  rw [residueAt_perron_pole 1 hx hp hg he, iteratedDeriv_one]
  unfold perronIntegrand
  simp only [id, Nat.factorial_one, Nat.cast_one, div_one, mul_one] at hd ⊢
  rw [hd.deriv, ← ofReal_log hx.le]
  field_simp
  ring

/-- A simple pole of F at zero becomes a double pole of the Perron integrand. -/
theorem residueAt_perron_zero_simple (hx : 0 < x) (hg : AnalyticAt ℂ g 0)
    (he : F =ᶠ[𝓝[≠] 0] fun s => g s / s) :
    residueAt (perronIntegrand F x) 0 = deriv g 0 + g 0 * (Real.log x : ℂ) := by
  have hd := hg.differentiableAt.hasDerivAt.fun_mul ((hasDerivAt_id (0 : ℂ)).const_cpow
    (.inl (ofReal_ne_zero.mpr hx.ne')))
  rw [residueAt_perron_zero_pole 1 hx hg (by simpa using he), iteratedDeriv_one]
  simpa [← ofReal_log hx.le] using hd.deriv

end AnalyticNumberTheory.DirichletSeries
