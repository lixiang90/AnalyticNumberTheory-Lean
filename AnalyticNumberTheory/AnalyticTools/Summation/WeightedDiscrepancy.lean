import AnalyticNumberTheory.AnalyticTools.Summation.Abel
import AnalyticNumberTheory.AnalyticTools.Summation.AbelMainTerm

/-!
# Partial summation of a counting discrepancy

Compare a weighted discrete count on (a,b] with the density of a differentiable main term.
A nonnegative decreasing weight costs at most twice its value at the left endpoint.
-/

open Finset MeasureTheory

namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Abel's identity on the positive integers, with a specified derivative d. -/
theorem abel_summation_Ioc_derivative {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (c : ℕ → ℂ) {w d : ℝ → ℂ} (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t)
    (hd : ContinuousOn d (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n * w n) =
      (∑ n ∈ Icc 1 ⌊b⌋₊, c n) * w b - (∑ n ∈ Icc 1 ⌊a⌋₊, c n) * w a -
      ∫ t in a..b, (∑ n ∈ Icc 1 ⌊t⌋₊, c n) * d t := by
  rw [abel_summation_Ioc_one c ha hab (fun t ht => (hw t ht).differentiableAt)
    (hd.congr fun t ht => (hw t ht).deriv)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun t ht => congrArg (_ * ·) (hw t ht).deriv

/-- The product of a prefix over positive integers and a continuous function
is integrable across the jumps of the prefix. -/
theorem intervalIntegrable_Icc_sum_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (c : ℕ → ℂ)
    {d : ℝ → ℂ} (hd : ContinuousOn d (Set.Icc a b)) :
    IntervalIntegrable (fun t => (∑ n ∈ Icc 1 ⌊t⌋₊, c n) * d t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [mul_comm] using integrableOn_mul_sum_Icc c (m := 1) ha hd.integrableOn_Icc

/-- Replacing the unweighted partial sums by F in an integer sum produces
two endpoint errors and an integral against the derivative of the weight. -/
theorem abel_summation_Ioc_main_term {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (c : ℕ → ℂ) {F g w d : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n * w n) - (∫ t in a..b, g t * w t) =
      ((∑ n ∈ Icc 1 ⌊b⌋₊, c n) - F b) * w b - ((∑ n ∈ Icc 1 ⌊a⌋₊, c n) - F a) * w a -
      ∫ t in a..b, ((∑ n ∈ Icc 1 ⌊t⌋₊, c n) - F t) * d t :=
  abel_main_term (P := fun t => ∑ n ∈ Icc 1 ⌊t⌋₊, c n) hab
    (abel_summation_Ioc_derivative ha hab c hw hd)
    (intervalIntegrable_Icc_sum_mul ha hab c hd) hF hg hw hd

/-- The error after multiplying by a differentiable complex weight is controlled
by the uniform discrepancy and the variation of the weight, including endpoints. -/
theorem norm_weighted_sum_sub_integral_complex {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (c : ℕ → ℂ) {F g w d : ℝ → ℂ}
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (d t) t) (hd : ContinuousOn d (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖(∑ n ∈ Icc 1 ⌊t⌋₊, c n) - F t‖ ≤ M) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n * w n) - (∫ t in a..b, g t * w t)‖ ≤
      M * (‖w a‖ + ‖w b‖ + ∫ t in a..b, ‖d t‖) :=
  norm_abel_main_term (P := fun t => ∑ n ∈ Icc 1 ⌊t⌋₊, c n) hab
    (abel_summation_Ioc_derivative ha hab c hw hd)
    (intervalIntegrable_Icc_sum_mul ha hab c hd) hF hg hw hd hM

/-- Suppose all partial sums on `[a,b]` differ from `F` by at most `M`, and `w` is a
nonnegative decreasing differentiable weight. The weighted count over `(a,b]` differs from
the integral of `w F'` by at most `2 M w(a)`, also when either endpoint carries an atom. -/
theorem norm_weighted_sum_sub_integral_of_partial_sums {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (c : ℕ → ℂ) (F g : ℝ → ℂ) (w w' : ℝ → ℝ)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (hw : ∀ t ∈ Set.Icc a b, HasDerivAt w (w' t) t) (hd : ContinuousOn w' (Set.Icc a b))
    (hw₀ : ∀ t ∈ Set.Icc a b, 0 ≤ w t) (hd₀ : ∀ t ∈ Set.Icc a b, w' t ≤ 0)
    (hM : ∀ t ∈ Set.Icc a b, ‖(∑ n ∈ Icc 1 ⌊t⌋₊, c n) - F t‖ ≤ M) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c n * (w n : ℂ)) -
      (∫ t in a..b, g t * (w t : ℂ))‖ ≤ 2 * M * w a := by
  let W (t : ℝ) : ℂ := w t
  let D (t : ℝ) : ℂ := w' t
  have hW (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt W (D t) t := (hw t ht).ofReal_comp
  have hD : ContinuousOn D (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn hd
  have h := norm_weighted_sum_sub_integral_complex ha hab c hF hg hW hD hM
  have inI {t : ℝ} (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc a b := by
    simpa only [Set.uIcc_of_le hab] using ht
  have hI : (∫ t in a..b, ‖D t‖) = w a - w b := by
    rw [intervalIntegral.integral_congr (g := fun t => -w' t) (by
      intro t ht
      simp [D, abs_of_nonpos (hd₀ t (inI ht))]),
      intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hw t (inI ht)) (hd.intervalIntegrable_of_Icc hab)]
    ring
  rw [hI, show ‖W a‖ = w a by simp [W, abs_of_nonneg (hw₀ a ⟨le_rfl, hab⟩)],
    show ‖W b‖ = w b by simp [W, abs_of_nonneg (hw₀ b ⟨hab, le_rfl⟩)]] at h
  exact h.trans_eq (by ring)

end AnalyticNumberTheory.AnalyticTools.Summation
