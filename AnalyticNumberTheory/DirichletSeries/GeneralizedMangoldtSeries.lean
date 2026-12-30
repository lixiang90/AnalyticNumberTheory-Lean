import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.DerivativeQuotients
import AnalyticNumberTheory.DirichletSeries.Operations
import AnalyticNumberTheory.PrimeDistribution.GeneralizedMangoldt

/-! # Higher logarithmic weights and zeta derivative quotients -/

noncomputable section
open Complex Filter AnalyticNumberTheory.PrimeDistribution
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt LSeries.notation

namespace AnalyticNumberTheory.DirichletSeries

variable {s : ℂ}

private theorem log_ppow_cast (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ((ArithmeticFunction.log.ppow k n : ℝ) : ℂ) = (LSeries.logMul^[k] 1) n := by
  induction k with
  | zero => simp [ArithmeticFunction.zeta_apply_ne hn]
  | succ k ih =>
    rw [ArithmeticFunction.ppow_succ,ArithmeticFunction.pmul_apply,ofReal_mul,ih,
      ArithmeticFunction.log_apply,natCast_log,Function.iterate_succ_apply',LSeries.logMul,mul_comm]

/-- Generalized von Mangoldt coefficients as a convolution of complex sequences. -/
theorem generalizedMangoldt_convolution (k : ℕ) :
    (fun n => (generalizedMangoldt k n : ℂ)) =
      (LSeries.logMul^[k] 1) ⍟ (fun n => (μ n : ℂ)) := by
  funext n
  rw [generalizedMangoldt,ArithmeticFunction.mul_apply,ofReal_sum,LSeries.convolution_def]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  rw [ofReal_mul,log_ppow_cast k (left_ne_zero_of_mul (he.trans_ne hn)),
    ArithmeticFunction.intCoe_apply,ofReal_intCast]

private theorem one_abscissa_lt (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv 1 < (s.re : EReal) := by
  rw [LSeries.abscissaOfAbsConv_one]
  exact_mod_cast hs

/-- In the half-plane of absolute convergence, differentiating the zeta
series k times inserts the kth power of the logarithm with sign (-1)^k. -/
theorem LSeries_logPow_one (hs : 1 < s.re) (k : ℕ) :
    LSeriesSummable (LSeries.logMul^[k] 1) s ∧
      LSeries (LSeries.logMul^[k] 1) s = (-1 : ℂ)^k * iteratedDeriv k riemannZeta s := by
  constructor
  · apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact one_abscissa_lt hs
  have he : riemannZeta =ᶠ[𝓝 s] LSeries 1 := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  rw [he.iteratedDeriv_eq k,LSeries_iteratedDeriv k (one_abscissa_lt hs),
    ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

/-- The generalized von Mangoldt series equals the signed kth derivative
of zeta divided by zeta. At order zero both sides are one. -/
theorem LSeries_generalizedMangoldt (hs : 1 < s.re) (k : ℕ) :
    LSeriesSummable (fun n => (generalizedMangoldt k n : ℂ)) s ∧
      LSeries (fun n => (generalizedMangoldt k n : ℂ)) s =
        (-1 : ℂ)^k * iteratedDeriv k riemannZeta s / riemannZeta s := by
  obtain ⟨h,h'⟩ := LSeries_logPow_one hs k
  have hm := LSeriesSummable_moebius_iff.mpr hs
  rw [generalizedMangoldt_convolution]
  refine ⟨h.convolution hm,?_⟩
  rw [LSeries_convolution' h hm,h',LSeries_moebius_eq_inv_riemannZeta hs,div_eq_mul_inv]

/-- Absolute convergence at order k+1 implies absolute convergence at order k.
The recursion dominates the preceding coefficients once log(n) is at least one. -/
theorem summable_generalizedMangoldt_of_succ {k : ℕ}
    (h : LSeriesSummable (fun n => (generalizedMangoldt (k+1) n : ℂ)) s) :
    LSeriesSummable (fun n => (generalizedMangoldt k n : ℂ)) s := by
  rw [LSeriesSummable] at h ⊢
  apply h.norm.of_norm_bounded_eventually_nat
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with n hn
  apply LSeries.norm_term_le
  rw [norm_real,norm_real,Real.norm_of_nonneg (generalizedMangoldt_nonneg _ _),
    Real.norm_of_nonneg (generalizedMangoldt_nonneg _ _),generalizedMangoldt_succ,
    add_apply,ArithmeticFunction.pmul_apply,ArithmeticFunction.log_apply,ArithmeticFunction.mul_apply]
  exact (le_mul_of_one_le_right (generalizedMangoldt_nonneg k n) hn).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun d _ =>
      mul_nonneg (generalizedMangoldt_nonneg _ _) ArithmeticFunction.vonMangoldt_nonneg))

/-- Every positive order has precisely the absolute convergence region Re(s) > 1. -/
theorem summable_generalizedMangoldt_iff {k : ℕ} (hk : 0 < k) :
    LSeriesSummable (fun n => (generalizedMangoldt k n : ℂ)) s ↔ 1 < s.re := by
  refine ⟨?_,fun hs => (LSeries_generalizedMangoldt hs k).1⟩
  induction k, hk using Nat.le_induction with
  | base => rw [generalizedMangoldt_one]; exact LSeriesSummable_vonMangoldt_iff.mp
  | succ k _ ih => exact fun h => ih (summable_generalizedMangoldt_of_succ h)

/-- The Dirichlet series of the two terms in Selberg's identity has sum ζ″(s)/ζ(s). -/
theorem LSeries_selberg_identity (hs : 1 < s.re) :
    LSeries (fun n => ((Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n/d) : ℝ) : ℂ)) s =
      iteratedDeriv 2 riemannZeta s / riemannZeta s := by
  have he (n : ℕ) :
      Λ n * Real.log n + (∑ d ∈ n.divisors, Λ d * Λ (n/d)) = generalizedMangoldt 2 n := by
    rw [show 2 = 1+1 from rfl,generalizedMangoldt_succ,generalizedMangoldt_one,
      add_apply,ArithmeticFunction.pmul_apply,ArithmeticFunction.log_apply,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => Λ x * Λ y)]
  simp_rw [he]
  rw [(LSeries_generalizedMangoldt hs 2).2]
  norm_num

/-- The analytic identity behind the Selberg coefficients at every regular
nonzero point of zeta, including points outside the convergence half-plane. -/
theorem zeta_deriv_logDeriv_add_sq (hs : s ≠ 1) (hne : riemannZeta s ≠ 0) :
    deriv (logDeriv riemannZeta) s + logDeriv riemannZeta s ^ 2 =
      iteratedDeriv 2 riemannZeta s / riemannZeta s :=
  AnalyticTools.ComplexAnalysis.deriv_logDeriv_add_sq (analyticOn_riemannZeta s hs) hne

/-- Separating the two logarithmic derivative terms gives the same Dirichlet
series as the arithmetic form of Selberg's identity. -/
theorem LSeries_selberg_logDeriv (hs : 1 < s.re) :
    LSeries (fun n => ((Λ n * Real.log n + ∑ d ∈ n.divisors, Λ d * Λ (n/d) : ℝ) : ℂ)) s =
      deriv (logDeriv riemannZeta) s + logDeriv riemannZeta s ^ 2 := by
  rw [LSeries_selberg_identity hs,zeta_deriv_logDeriv_add_sq
    (by rintro rfl; simp at hs) (riemannZeta_ne_zero_of_one_lt_re hs)]

end AnalyticNumberTheory.DirichletSeries
