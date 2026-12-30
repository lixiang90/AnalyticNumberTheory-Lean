import AnalyticNumberTheory.DirichletSeries.FrequencyDensity
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! # Uniform absolute convergence on a closed right half-plane -/

noncomputable section
open Complex Filter Set
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {F : DirichletFrequency} {a : ℕ → ℂ} {s₀ : ℂ}

/-- Each term on the closed half-plane is dominated by its norm at the base point. -/
theorem norm_term_le_of_re_le {s : ℂ} (hs : s₀.re ≤ s.re) (n : ℕ) :
    ‖a n * Complex.exp (-s * F n)‖ ≤ ‖a n * Complex.exp (-s₀ * F n)‖ := by
  simp only [norm_mul,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (F.nonneg n)))
    (norm_nonneg _)

/-- The norm series converges uniformly on the entire closed half-plane
through an absolute convergence point, with no imaginary-part restriction. -/
theorem AbsConvergesAt.hasSumUniformlyOn_norm (h : F.AbsConvergesAt a s₀) :
    HasSumUniformlyOn (fun n (s : ℂ) => ‖a n * Complex.exp (-s * F n)‖)
      (fun s => ∑' n, ‖a n * Complex.exp (-s * F n)‖) {s | s₀.re ≤ s.re} := by
  apply HasSumUniformlyOn.of_norm_le_summable (show Summable _ from h).norm
  intro n s hs
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_term_le_of_re_le hs n

/-- Uniform summation over finite subsets agrees with the ordered sum throughout
the same closed half-plane, including on the boundary. -/
theorem AbsConvergesAt.hasSumUniformlyOn (h : F.AbsConvergesAt a s₀) :
    HasSumUniformlyOn (fun n (s : ℂ) => a n * Complex.exp (-s * F n))
      (F.sum a) {s | s₀.re ≤ s.re} := by
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  have ht := tendstoUniformlyOn_tsum (f := fun n (s : ℂ) => a n * Complex.exp (-s * F n))
    (s := {s | s₀.re ≤ s.re}) (show Summable _ from h).norm (fun n _ hs => norm_term_le_of_re_le hs n)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN
  intro s hs
  rw [(h.of_re_le (w := s) hs).sum_eq_tsum]
  exact hN s hs

/-- Uniform convergence of initial segments on a closed right half-plane. -/
theorem AbsConvergesAt.tendstoUniformlyOn_partialSum (h : F.AbsConvergesAt a s₀) :
    TendstoUniformlyOn (fun N s => F.partialSum a s N) (F.sum a) atTop
      {s : ℂ | s₀.re ≤ s.re} :=
  h.hasSumUniformlyOn.tendstoUniformlyOn_finsetRange

/-- Real frequency cutoffs also converge uniformly on the closed half-plane. -/
theorem AbsConvergesAt.tendstoUniformlyOn_summatory (h : F.AbsConvergesAt a s₀) :
    TendstoUniformlyOn (fun u s => F.summatory a s u) (F.sum a) atTop
      {s : ℂ | s₀.re ≤ s.re} := by
  have ht := h.tendstoUniformlyOn_partialSum
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  exact fun ε hε => F.tendsto_count_atTop.eventually (ht ε hε)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
