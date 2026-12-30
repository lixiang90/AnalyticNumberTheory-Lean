import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingSharpBounds

/-! # Enveloping Stirling expansions on the full positive real axis -/

noncomputable section
open Complex Finset Set
open scoped Nat
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.AnalyticTools.Gamma

/-- At a positive argument the remainder integral is a strictly intermediate
fraction of the first omitted term, of the same sign. -/
theorem stirlingDifferenceReal_eq_fraction {m p : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    {x : ℝ} (hx : 0 < x) :
    ∃ θ ∈ Ioo (0:ℝ) 1, stirlingDifferenceReal (2*m) p x =
      θ * (bernoulliKernel (2*m) 0 / ((p:ℝ)*x^p)) := by
  let A := (-1:ℝ)^(m+1)
  let B := bernoulliKernel (2*m) 0 / ((p:ℝ)*x^p)
  let D := stirlingDifferenceReal (2*m) p x
  have hd : 0 < A*D := stirlingDifferenceReal_sign hm hp hx
  have hb : 0 < A*B := by
    rw [show A*B = (A*bernoulliKernel (2*m) 0) / ((p:ℝ)*x^p) by unfold B; ring]
    exact div_pos (bernoulliKernel_even_sign hm) (by positivity)
  have hlt : A*D < A*B := by
    rw [← abs_of_pos hd, ← abs_of_pos hb, abs_mul, abs_mul A B]
    refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr (by unfold A; positivity))
    rw [show |B| = |bernoulliKernel (2*m) 0| / ((p:ℝ)*x^p) by
      unfold B; rw [abs_div, abs_of_pos (show 0 < (p:ℝ)*x^p by positivity)]]
    exact abs_stirlingDifferenceReal_lt hm hp hx
  refine ⟨A*D / (A*B), ⟨div_pos hd hb, (div_lt_one hb).mpr hlt⟩, ?_⟩
  change D = A*D/(A*B)*B
  rw [mul_div_mul_left _ _ (show A ≠ 0 by unfold A; positivity),
    div_mul_cancel₀ _ (right_ne_zero_of_mul hb.ne')]

/-- The real truncation after m odd inverse powers. -/
def realLogGammaApprox (m : ℕ) (x : ℝ) : ℝ :=
  (x-1/2)*Real.log x - x + Real.log (2*Real.pi)/2 +
    ∑ j ∈ range m, stirlingCoefficient (2*j)/x^(2*j+1)

/-- Compatibility of the truncated real and complex expansions. -/
theorem logGammaApprox_ofReal (m : ℕ) {x : ℝ} (hx : 0 < x) :
    logGammaApprox m x = (realLogGammaApprox m x : ℂ) := by
  rw [logGammaApprox, logGammaMain, ← ofReal_log hx.le, ← ofReal_log (by positivity),
    realLogGammaApprox]
  push_cast
  ring

/-- Every positive real argument is covered, with a strict fraction between
zero and one multiplying the first omitted correction. -/
theorem real_logGamma_sub_approx_eq_fraction (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ θ ∈ Ioo (0:ℝ) 1, Real.log (Real.Gamma x) - realLogGammaApprox m x =
      θ * (stirlingCoefficient (2*m) / x^(2*m+1)) := by
  obtain ⟨θ,hθ,h⟩ := stirlingDifferenceReal_eq_fraction (Nat.succ_pos m) (Nat.succ_pos (2*m)) hx
  have he := logGamma_sub_approx_eq_difference m (ofReal_mem_slitPlane.mpr hx)
  rw [logGamma_ofReal hx, logGammaApprox_ofReal m hx, stirlingDifference_ofReal, h] at he
  refine ⟨θ,hθ,?_⟩
  apply ofReal_injective
  rw [ofReal_sub, he, stirlingCoefficient, Nat.factorial_succ (2*m), Nat.mul_succ]
  have hn : ((2*m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ofReal_mul, ofReal_div, ofReal_natCast, ofReal_pow, Nat.cast_mul]
  field_simp [hn, ofReal_ne_zero.mpr hx.ne']

/-- The analogous fractional remainder for digamma, with the opposite sign. -/
theorem digamma_sub_approx_eq_fraction (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ θ ∈ Ioo (0:ℝ) 1, digamma x - digammaApprox m x =
      -(θ:ℂ) * ((2*m+1:ℕ) * (stirlingCoefficient (2*m):ℂ) / (x:ℂ)^(2*m+2)) := by
  obtain ⟨θ,hθ,h⟩ := stirlingDifferenceReal_eq_fraction (Nat.succ_pos m) (Nat.succ_pos (2*m+1)) hx
  refine ⟨θ,hθ,?_⟩
  rw [digamma_sub_approx_eq_difference m (ofReal_mem_slitPlane.mpr hx),
    stirlingDifference_ofReal, h, stirlingCoefficient,
    Nat.factorial_succ (2*m+1), Nat.factorial_succ (2*m), Nat.mul_succ]
  have hn : ((2*m+2:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ofReal_mul, ofReal_div, ofReal_natCast, ofReal_pow, Nat.cast_mul]
  field_simp [hn, ofReal_ne_zero.mpr hx.ne']

end AnalyticNumberTheory.AnalyticTools.Gamma
