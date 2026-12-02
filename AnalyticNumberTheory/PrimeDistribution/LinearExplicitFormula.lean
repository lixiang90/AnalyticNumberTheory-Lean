import AnalyticNumberTheory.AnalyticTools.LinearPoleMean
import AnalyticNumberTheory.DirichletSeries.LinearMean
import AnalyticNumberTheory.PrimeDistribution.ShiftedZeroFormula

/-! # The linear mean of the Chebyshev function

Integrating ψ in the original variable gives the kernel
(x^(ρ+1)−1)/(ρ(ρ+1)). Both zero families contribute absolutely convergent
series, with the integration constant fixed at x = 1.
-/

noncomputable section

open Complex MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

private theorem zero_re_bound (Z : ZetaZeroEnumeration) (n : ℕ) : (Z.zero n).re ≤ 1 :=
  (mem_criticalStripZeros.mp (Z.mem_strip n)).2.2.le

private theorem zero_ne_neg_one (Z : ZetaZeroEnumeration) (n : ℕ) : Z.zero n ≠ -1 := by
  intro h
  have hp := (mem_criticalStripZeros.mp (Z.mem_strip n)).2.1
  rw [h] at hp
  norm_num at hp

private theorem trivial_re_bound (n : ℕ) : (trivialZetaZero n).re ≤ -2 := by
  simp [trivialZetaZero, Complex.mul_re]

private theorem trivial_ne_neg_one (n : ℕ) : trivialZetaZero n ≠ -1 := by
  intro h
  have hp := trivial_re_bound n
  rw [h] at hp
  norm_num at hp

/-- Both series of the linear explicit formula converge absolutely for every x ≥ 1. -/
theorem summable_norm_linearPoleWeight_zeta (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 1 ≤ x) :
    (Summable fun n => ‖linearPoleWeight (Z.zero n) x‖) ∧
      Summable fun n => ‖linearPoleWeight (trivialZetaZero n) x‖ :=
  ⟨(hasSum_linearPoleWeight zero_le_one (zero_re_bound Z) Z.summable_inv_sq
    Z.zero_ne_zero (zero_ne_neg_one Z) hx).summable.norm,
   (hasSum_linearPoleWeight (b := 0) le_rfl (fun n => (trivial_re_bound n).trans (by norm_num))
    summable_trivialZetaZero_inv_sq trivialZetaZero_ne_zero trivial_ne_neg_one hx).summable.norm⟩

/-- The integral of the inclusive Chebyshev function is the finite sum with weights x−n,
including the case in which x is a prime power. -/
theorem linearWeightedSum_vonMangoldt_eq_integral_psi {x : ℝ} (hx : 1 ≤ x) :
    linearWeightedSum (fun n => (Λ n : ℂ)) x = ∫ t in (1 : ℝ)..x, (Chebyshev.psi t : ℂ) := by
  rw [linearWeightedSum_eq_integral _ hx]
  exact intervalIntegral.integral_congr fun t _ => by simp [psi_eq_sum_Icc]

/-- The normalized first linear mean of the von Mangoldt coefficients, expanded in the
pole at one, the constant at zero, and both families of zeta zeros with multiplicity. -/
theorem linearWeightedSum_vonMangoldt_explicit_formula (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 1 ≤ x) :
    linearWeightedSum (fun n => (Λ n : ℂ)) x =
      ((x : ℂ)^2-1)/2 - Complex.log (2*(Real.pi : ℂ))*((x : ℂ)-1) -
        (∑' n, linearPoleWeight (Z.zero n) x) - ∑' n, linearPoleWeight (trivialZetaZero n) x := by
  let u := Real.log x
  let C := Complex.log (2*(Real.pi : ℂ))
  let N (t : ℝ) := ∑' n, integratedPole (Z.zero n) t
  let T (t : ℝ) := ∑' n, integratedPole (trivialZetaZero n) t
  have hu : 0 ≤ u := Real.log_nonneg hx
  have ht (n : ℕ) : (trivialZetaZero n).re ≤ 0 := (trivial_re_bound n).trans (by norm_num)
  have hp : Continuous (integratedPole 1) := by unfold integratedPole; fun_prop
  have hC : Continuous (fun t : ℝ => C*(t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hN : Continuous N := continuous_tsum_integratedPole zero_le_one (zero_re_bound Z) Z.summable_inv_sq
  have hT : Continuous T := continuous_tsum_integratedPole le_rfl ht summable_trivialZetaZero_inv_sq
  have h := exponentialShiftOfPrimitive_neg_one_logWeightedSum (fun n => (Λ n : ℂ)) hx
  have heq : Set.EqOn (integratedZetaZeroSum Z) (fun t => logWeightedSum (fun n => (Λ n : ℂ)) (Real.exp t))
      (uIcc 0 u) := by
    rw [uIcc_of_le hu]
    intro t htu
    simpa only [Real.log_exp] using integratedZetaZeroSum_eq_logWeightedSum Z (Real.one_le_exp htu.1)
  rw [← exponentialShiftOfPrimitive_congr (-1) heq] at h
  change exponentialShiftOfPrimitive (-1) u (fun t => integratedPole 1 t-C*(t:ℂ)-N t-T t) = _ at h
  have hA : Continuous (fun t : ℝ => integratedPole 1 t-C*(t:ℂ)) := hp.sub hC
  have hB : Continuous (fun t : ℝ => integratedPole 1 t-C*(t:ℂ)-N t) := hA.sub hN
  rw [exponentialShiftOfPrimitive_sub _ _ hB hT,
    exponentialShiftOfPrimitive_sub _ _ hA hN, exponentialShiftOfPrimitive_sub _ _ hp hC,
    exponentialShiftOfPrimitive_neg_one_integratedPole one_ne_zero (by norm_num) hx] at h
  have hL := exponentialShiftOfPrimitive_linear_of_ne_zero (y := -1) (by norm_num) u C
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, ← Complex.ofReal_exp,
    Real.exp_log (zero_lt_one.trans_le hx), u] at hL
  have hn := (hasSum_linearPoleWeight zero_le_one (zero_re_bound Z) Z.summable_inv_sq
    Z.zero_ne_zero (zero_ne_neg_one Z) hx).tsum_eq
  have htr := (hasSum_linearPoleWeight le_rfl ht summable_trivialZetaZero_inv_sq
    trivialZetaZero_ne_zero trivial_ne_neg_one hx).tsum_eq
  change (∑' n, linearPoleWeight (Z.zero n) x) = -exponentialShiftOfPrimitive (-1) u N at hn
  change (∑' n, linearPoleWeight (trivialZetaZero n) x) = -exponentialShiftOfPrimitive (-1) u T at htr
  have h₁ : linearPoleWeight 1 x = ((x : ℂ)^2-1)/2 := by
    norm_num [linearPoleWeight]
  rw [h₁, hL] at h
  rw [hn, htr]
  change linearWeightedSum _ x = _ - C * _ - _ - _
  linear_combination h

/-- The full zero expansion of the ordinary integral ∫₁ˣ ψ(t) dt. The same equality
holds at x = 1 and at every integer endpoint. -/
theorem integral_psi_linear_explicit_formula (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, (Chebyshev.psi t : ℂ)) =
      ((x : ℂ)^2-1)/2 - Complex.log (2*(Real.pi : ℂ))*((x : ℂ)-1) -
        (∑' n, linearPoleWeight (Z.zero n) x) - ∑' n, linearPoleWeight (trivialZetaZero n) x := by
  rw [← linearWeightedSum_vonMangoldt_eq_integral_psi hx, linearWeightedSum_vonMangoldt_explicit_formula Z hx]

end AnalyticNumberTheory.PrimeDistribution
