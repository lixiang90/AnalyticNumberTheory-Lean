import AnalyticNumberTheory.PrimeDistribution.PrimeCharacterSeries
import AnalyticNumberTheory.DirichletLFunctions.PrimeEulerRemainders
import AnalyticNumberTheory.DirichletLFunctions.PolyaTruncation
import AnalyticNumberTheory.DirichletSeries.EulerProduct

/-! # The ordered Euler product of a nonprincipal character on Re(s)=1

Separate the logarithms into their linear prime sum and an absolutely
convergent correction. Abel limits from the right identify the exponential
with the analytically continued L-function, including its value at one.
-/

noncomputable section

open Complex Finset Filter Set
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DirichletLFunctions
open scoped Topology

namespace AnalyticNumberTheory.PrimeDistribution

private theorem tendsto_primeEulerProduct_exp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) (hc : DirichletConvergesAt (primeCharacterCoeff χ (fun _ => 1)) s) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N, (1 - primeEulerTerm χ p s)⁻¹) atTop
      (𝓝 (exp (dirichletSum (primeCharacterCoeff χ (fun _ => 1)) s + ∑' n, primeEulerLogRemainder χ s n))) := by
  have hlin : Tendsto (fun N => ∑ p ∈ Nat.primesLE N, primeEulerTerm χ p s) atTop
      (𝓝 (dirichletSum (primeCharacterCoeff χ (fun _ => 1)) s)) := by
    apply hc.tendsto.congr
    intro N
    simp only [dirichletPartialSum_primeCharacterCoeff, Complex.ofReal_one, mul_one, primeEulerTerm]
  have hrem := (summable_primeEulerLogRemainder χ hs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply (continuous_exp.continuousAt.tendsto.comp (hlin.add hrem)).congr
  intro N
  exact exp_primeSum_add_logRemainder χ N hs

private theorem LFunction_eq_exp_primeSums_of_one_lt_re {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) : χ.LFunction s =
      exp (dirichletSum (primeCharacterCoeff χ (fun _ => 1)) s + ∑' n, primeEulerLogRemainder χ s n) := by
  have hc := dirichletConvergesAt_of_re_lt_re (dirichletConvergesAt_primeCharacterCoeff hχ (s := 1) rfl) hs
  apply tendsto_nhds_unique _ (tendsto_primeEulerProduct_exp χ hs.le hc)
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (dirichletLSeries_eulerProduct_tendsto χ hs).comp (tendsto_add_atTop_nat 1)

/-- The exponential of the ordered linear prime sum and its absolutely convergent correction equals L on Re(s)=1. -/
theorem LFunction_eq_exp_primeSums_of_re_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s.re = 1) : χ.LFunction s =
      exp (dirichletSum (primeCharacterCoeff χ (fun _ => 1)) s + ∑' n, primeEulerLogRemainder χ s n) := by
  have hpath : Tendsto (fun u : ℝ => s+(u : ℂ)) (𝓝[>] 0) (𝓝 s) := by
    have h : Continuous (fun u : ℝ => s+(u : ℂ)) := continuous_const.add continuous_ofReal
    simpa only [ofReal_zero, add_zero] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hin : ∀ᶠ u : ℝ in 𝓝[>] 0, 1 < (s+(u : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa only [add_re, ofReal_re, hs, lt_add_iff_pos_right] using (show 0 < u from hu)
  have hwithin : Tendsto (fun u : ℝ => s+(u : ℂ)) (𝓝[>] 0) (𝓝[{z : ℂ | 1 ≤ z.re}] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpath, hin.mono (fun _ hu => hu.le)⟩
  have hcorr := (continuousOn_tsum_primeEulerLogRemainder χ s hs.ge).tendsto.comp hwithin
  have hlin := (dirichletConvergesAt_primeCharacterCoeff hχ hs).tendsto_dirichletSum_add_real
  have hL := (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt.tendsto.comp hpath
  apply tendsto_nhds_unique hL
  apply (continuous_exp.continuousAt.tendsto.comp (hlin.add hcorr)).congr'
  filter_upwards [hin] with u hu
  exact (LFunction_eq_exp_primeSums_of_one_lt_re hχ hu).symm

/-- Truncating at successive prime cutoffs gives the Euler product on the entire boundary line. -/
theorem tendsto_primeEulerProduct_of_re_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s.re = 1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N, (1-χ p*(p : ℂ)^(-s))⁻¹) atTop (𝓝 (χ.LFunction s)) := by
  rw [LFunction_eq_exp_primeSums_of_re_eq_one hχ hs]
  exact tendsto_primeEulerProduct_exp χ hs.ge (dirichletConvergesAt_primeCharacterCoeff hχ hs)

/-- At one the ordered product of reciprocal character Euler factors converges to L(1,χ). -/
theorem tendsto_primeEulerProduct_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Tendsto (fun N => ∏ p ∈ Nat.primesLE N, (1-χ p/(p : ℂ))⁻¹) atTop (𝓝 (χ.LFunction 1)) := by
  simpa only [cpow_neg_one, div_eq_mul_inv] using tendsto_primeEulerProduct_of_re_eq_one hχ (s := 1) rfl

/-- The ordinary harmonic character sums and the prime-ordered Euler products have the same limit. -/
theorem harmonicSum_sub_primeEulerProduct_tendsto_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ)) -
      ∏ p ∈ Nat.primesLE N, (1-χ p/(p : ℂ))⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_dirichletPoly_LFunction hχ (s := 1) (by norm_num)).sub (tendsto_primeEulerProduct_one hχ)
  simpa only [dirichletPoly, cpow_neg_one, div_eq_mul_inv, sub_self] using h

end AnalyticNumberTheory.PrimeDistribution
