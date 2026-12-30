import AnalyticNumberTheory.DirichletSeries.AbscissaCriteria
import AnalyticNumberTheory.DirichletSeries.FrequencyPositive

/-! # Shifted logarithmic frequencies and Hurwitz series -/

noncomputable section
open Complex Filter Set
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {a : ℝ}

/-- The frequency log((n+a)/a) starts at zero for every positive real shift.
The shift of the logarithm keeps the first term even for 0 < a < 1. -/
def shiftedLogarithmic (a : ℝ) (ha : 0 < a) : DirichletFrequency where
  exponent n := Real.log ((n:ℝ)+a) - Real.log a
  nonneg_zero := by simp
  strictMono := by
    intro i j hij
    rw [sub_lt_sub_iff_right]
    exact Real.log_lt_log (by positivity) (by gcongr)
  tendsto_atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop))

/-- At shift one this frequency specializes to the ordinary one. -/
theorem shiftedLogarithmic_one : shiftedLogarithmic 1 zero_lt_one = logarithmic := by
  unfold shiftedLogarithmic logarithmic
  congr 1
  funext n
  simp

/-- The normalized term differs from the Hurwitz summand by a single factor
independent of n. -/
theorem shiftedLogarithmic_term (ha : 0 < a) (s : ℂ) (n : ℕ) :
    Complex.exp (-s * shiftedLogarithmic a ha n) =
      (a:ℂ)^s * (1 / ((n:ℂ)+a)^s) := by
  have hn : 0 < (n:ℝ)+a := by positivity
  have he : (n:ℂ)+a = (((n:ℝ)+a:ℝ):ℂ) := by simp
  rw [he, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn.ne'),
    ← ofReal_log ha.le, ← ofReal_log hn.le, one_div, ← exp_neg, ← exp_add]
  change Complex.exp (-s * ((Real.log ((n:ℝ)+a) - Real.log a : ℝ):ℂ)) = _
  rw [ofReal_sub]
  congr 1
  ring

/-- Finite partial sums with arbitrary coefficients respect this normalization. -/
theorem shiftedLogarithmic_partialSum (ha : 0 < a) (c : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    (shiftedLogarithmic a ha).partialSum c s N =
      (a:ℂ)^s * ∑ n ∈ Finset.range N, c n / ((n:ℂ)+a)^s := by
  rw [partialSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [shiftedLogarithmic_term,one_div,div_eq_mul_inv]
  ring

/-- Absolute convergence of the unnormalized Hurwitz series for a positive
shift has the strict threshold one. -/
theorem summable_hurwitz_iff (ha : 0 < a) (s : ℂ) :
    Summable (fun n : ℕ => 1 / ((n:ℂ)+a)^s) ↔ 1 < s.re := by
  rw [← summable_norm_iff,← Real.summable_one_div_nat_add_rpow a s.re]
  apply summable_congr_atTop
  refine Eventually.of_forall fun n => ?_
  have hn : 0 < (n:ℝ)+a := by positivity
  dsimp only
  rw [norm_div,norm_one,show (n:ℂ)+a = (((n:ℝ)+a:ℝ):ℂ) by simp,
    norm_cpow_eq_rpow_re_of_pos hn,abs_of_pos hn]

/-- The ordinary and normalized series have the same absolute convergence test. -/
theorem shiftedLogarithmic_absConvergesAt_iff (ha : 0 < a) (s : ℂ) :
    (shiftedLogarithmic a ha).AbsConvergesAt (fun _ => 1) s ↔ 1 < s.re := by
  simp only [AbsConvergesAt,one_mul,shiftedLogarithmic_term]
  rw [summable_mul_left_iff (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr ha.ne'))),summable_hurwitz_iff ha]

/-- The ordered and absolute convergence abscissae are both one, uniformly
in the choice of a positive Hurwitz shift. -/
theorem shiftedLogarithmic_abscissae (ha : 0 < a) :
    (shiftedLogarithmic a ha).abscissa (fun _ => 1) = 1 ∧
    (shiftedLogarithmic a ha).absoluteAbscissa (fun _ => 1) = 1 := by
  have h : (shiftedLogarithmic a ha).absoluteAbscissa (fun _ => 1) = 1 := by
    refine absoluteAbscissa_eq_iff_threshold.mpr ⟨fun σ hσ => ?_,fun σ hσ hc => ?_⟩
    · rw [shiftedLogarithmic_absConvergesAt_iff,ofReal_re]
      exact_mod_cast hσ
    · have h' : σ < 1 := by exact_mod_cast hσ
      exact h'.not_gt ((shiftedLogarithmic_absConvergesAt_iff ha σ).mp hc)
  have he := absoluteAbscissa_eq_of_nonneg (F := shiftedLogarithmic a ha)
    (a := fun _ => 1) (fun _ => zero_le_one)
  simp only [ofReal_one] at he
  exact ⟨he.symm.trans h,h⟩

/-- Ordered convergence is equivalent to that of the unnormalized series.
This applies even at points where absolute convergence is unavailable. -/
theorem shiftedLogarithmic_convergesAt_iff (ha : 0 < a) (c : ℕ → ℂ) (s : ℂ) :
    (shiftedLogarithmic a ha).ConvergesAt c s ↔
      ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n / ((n:ℂ)+a)^s)
        atTop (𝓝 L) := by
  simp only [ConvergesAt,funext (shiftedLogarithmic_partialSum ha c s)]
  have hne : (a:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ha.ne'))
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨_,by simpa only [inv_mul_cancel_left₀ hne] using hL.const_mul ((a:ℂ)^s)⁻¹⟩
  · rintro ⟨L,hL⟩
    exact ⟨_,hL.const_mul ((a:ℂ)^s)⟩

/-- The abscissae of the Riemann zeta series in the ordinary convention,
where the coefficient at zero is ignored. -/
theorem riemannZeta_abscissae :
    abscissaOfConvergence (fun _ => 1) = 1 ∧
    LSeries.abscissaOfAbsConv (fun _ => 1) = 1 := by
  rw [← logarithmic_abscissa,← logarithmic_absoluteAbscissa,← shiftedLogarithmic_one]
  exact shiftedLogarithmic_abscissae zero_lt_one

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
