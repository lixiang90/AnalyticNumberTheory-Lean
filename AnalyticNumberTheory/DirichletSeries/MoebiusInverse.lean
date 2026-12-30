import AnalyticNumberTheory.DirichletSeries.EulerProduct

/-! # The reciprocal series of completely multiplicative coefficients -/

noncomputable section
open Complex Filter Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation
namespace AnalyticNumberTheory.DirichletSeries

/-- Pointwise multiplication by the Möbius function, as distinct from
Dirichlet convolution with that function. -/
def moebiusTwist (f : ℕ → ℂ) (n : ℕ) : ℂ := (μ n:ℂ) * f n

variable {f : ℕ → ℂ} {s : ℂ}

/-- The twist never increases the modulus of a coefficient. -/
theorem norm_moebiusTwist_le (f : ℕ → ℂ) (n : ℕ) : ‖moebiusTwist f n‖ ≤ ‖f n‖ := by
  rw [moebiusTwist,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

/-- Absolute convergence transfers from any coefficients to their Möbius twist. -/
theorem LSeriesSummable_moebiusTwist (h : LSeriesSummable f s) :
    LSeriesSummable (moebiusTwist f) s := by
  rw [LSeriesSummable,← summable_norm_iff] at h ⊢
  exact h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
    LSeries.norm_term_le s (norm_moebiusTwist_le f n))

/-- The absolute abscissa can decrease upon twisting by Möbius. -/
theorem abscissaOfAbsConv_moebiusTwist_le (f : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (moebiusTwist f) ≤ LSeries.abscissaOfAbsConv f :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _ h =>
    LSeriesSummable_moebiusTwist (LSeriesSummable_of_abscissaOfAbsConv_lt_re h)

/-- A completely multiplicative sequence has Möbius twist as its Dirichlet inverse. -/
theorem IsCompletelyMultiplicative.moebiusTwist_convolution (hf : IsCompletelyMultiplicative f) :
    moebiusTwist f ⍟ f = δ := by
  funext n
  simp only [LSeries.convolution_def]
  have he : (∑ p ∈ n.divisorsAntidiagonal, moebiusTwist f p.1 * f p.2) =
      ∑ p ∈ n.divisorsAntidiagonal, (μ p.1:ℂ) * f n := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [moebiusTwist,mul_assoc,← hf.2.2,(Nat.mem_divisorsAntidiagonal.mp hp).1]
  rw [he,Nat.sum_divisorsAntidiagonal (f := fun x _ => (μ x:ℂ)*f n),← Finset.sum_mul,
    ← Int.cast_sum,← ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply,LSeries.delta]
  by_cases hn : n = 1
  · simp [hn,hf.2.1]
  · simp [hn]

/-- The product identity holds at every point of absolute convergence of f,
including any such points on its bounding line. -/
theorem IsCompletelyMultiplicative.LSeries_mul_moebiusTwist (hf : IsCompletelyMultiplicative f)
    (h : LSeriesSummable f s) : LSeries (moebiusTwist f) s * LSeries f s = 1 := by
  rw [← LSeries_convolution' (LSeriesSummable_moebiusTwist h) h,
    hf.moebiusTwist_convolution,LSeries_delta,Pi.one_apply]

/-- Dirichlet series inversion under the sole absolute convergence hypothesis
on the original completely multiplicative series. -/
theorem IsCompletelyMultiplicative.LSeries_moebiusTwist (hf : IsCompletelyMultiplicative f)
    (h : LSeriesSummable f s) : LSeries (moebiusTwist f) s = (LSeries f s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (hf.LSeries_mul_moebiusTwist h)

end AnalyticNumberTheory.DirichletSeries
