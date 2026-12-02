import AnalyticNumberTheory.DirichletLFunctions.PolyaTruncation
import AnalyticNumberTheory.DirichletLFunctions.AbsolutePolynomialBounds
import AnalyticNumberTheory.DirichletSeries.PolynomialDerivatives
import Mathlib.Analysis.Complex.Liouville

/-! # Pólya–Vinogradov truncation for all derivatives of L-functions

A Cauchy circle of radius 1/(4+log(M+1)) changes the cutoff power by a
factor of at most e. Its inverse radius supplies one logarithm for each
derivative, uniformly throughout the closed half-plane Re(s) ≥ 1/2.
-/

noncomputable section

open Complex Finset Metric
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Uniform error on Re(s) ≥ 1/2 for the finite logarithm-weighted polynomial for the kth L-derivative. -/
theorem norm_iteratedDeriv_LFunction_sub_polynomial_polya {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hσ : 1/2 ≤ s.re) (M k : ℕ) :
    let A := ((M+1 : ℕ) : ℝ)
    ‖iteratedDeriv k χ.LFunction s -
      dirichletPoly (fun n : ℕ => (-Complex.log n)^k*χ n) M s‖ ≤
      (k.factorial : ℝ)*(16*Real.exp 1*Real.sqrt q*Real.log q*(1+‖s‖)*A^(-s.re))*
        (4+Real.log A)^k := by
  intro A
  let U := 1+‖s‖
  let δ := (4+Real.log A)⁻¹
  let P := dirichletPoly (fun n : ℕ => χ n) M
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast Nat.succ_pos M
  have hA₀ := zero_lt_one.trans_le hA
  have hlog := Real.log_nonneg hA
  have hU : 0 < U := by dsimp [U]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsma : δ ≤ 1/4 := by
    dsimp only [δ]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδlog : Real.log A*δ ≤ 1 := calc
    _ ≤ (4+Real.log A)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = _ := mul_inv_cancel₀ (by positivity)
  let B := 16*Real.exp 1*Real.sqrt q*Real.log q*U*A^(-s.re)
  have hL := differentiable_LFunction_of_ne_one hχ
  have hP : Differentiable ℂ P := differentiable_dirichletPoly _ _
  have hb (z : ℂ) (hz : z ∈ sphere s δ) : ‖(χ.LFunction-P) z‖ ≤ B := by
    have hd : ‖z-s‖ = δ := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have hr : |z.re-s.re| ≤ δ := by simpa only [Complex.sub_re,hd] using Complex.abs_re_le_norm (z-s)
    have hzre : 1/4 ≤ z.re := by linarith [(abs_le.mp hr).1]
    have hz0 : 0 < z.re := by linarith
    have hzu : ‖z‖ ≤ U := by
      have he := norm_le_norm_sub_add z s
      rw [hd] at he
      dsimp [U]; linarith
    have hscale : ‖z‖/z.re ≤ 4*U := (div_le_iff₀ hz0).mpr (by
      nlinarith only [hzu,mul_le_mul_of_nonneg_left hzre hU.le])
    have hpow : A^(-z.re) ≤ A^(-s.re)*Real.exp 1 := calc
      _ ≤ A^(-s.re+δ) := Real.rpow_le_rpow_of_exponent_le hA (by linarith [(abs_le.mp hr).1])
      _ = A^(-s.re)*Real.exp (Real.log A*δ) := by rw [Real.rpow_add hA₀, Real.rpow_def_of_pos hA₀ δ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδlog) (Real.rpow_nonneg hA₀.le _)
    have he := norm_LFunction_sub_polynomial_polya hq hχ hz0 M
    change ‖(χ.LFunction-P) z‖ ≤ (4*Real.sqrt q*Real.log q)*(‖z‖/z.re)*A^(-z.re) at he
    have hqlog := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast (by omega : 1≤q))
    apply he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hscale (by positivity)) hpow
      (Real.rpow_nonneg hA₀.le _) (by positivity)).trans_eq ?_)
    dsimp [B]; ring
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ (hL.sub hP).diffContOnCl hb
  rw [iteratedDeriv_sub (hL.analyticAt s).contDiffAt (hP.analyticAt s).contDiffAt] at H
  change ‖iteratedDeriv k χ.LFunction s-iteratedDeriv k (dirichletPoly (fun n : ℕ => χ n) M) s‖ ≤ _ at H
  simpa only [iteratedDeriv_dirichletPoly, δ, inv_pow, div_inv_eq_mul, B, U] using H

end AnalyticNumberTheory.DirichletLFunctions
