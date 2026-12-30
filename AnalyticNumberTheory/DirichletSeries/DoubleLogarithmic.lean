import AnalyticNumberTheory.DirichletSeries.DensitySharpness
import AnalyticNumberTheory.AnalyticTools.Summation.PowerLogSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Double logarithmic frequencies and their absolute convergence tests -/

noncomputable section
open Complex Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

/-- Frequencies log log m start at m = 3 so that every frequency is positive. -/
def doubleLogarithmic : DirichletFrequency where
  exponent n := Real.log (Real.log ((n+3:ℕ):ℝ))
  nonneg_zero := by
    apply Real.log_nonneg
    norm_num
    linarith [Real.log_three_gt_d9]
  strictMono := by
    intro i j hij
    apply Real.log_lt_log (Real.log_pos (by exact_mod_cast (show 1 < i+3 by omega)))
    exact Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 3)
  tendsto_atTop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)))

/-- The real exponential weight is a real power of the logarithm. -/
theorem exp_doubleLogarithmic (r : ℝ) (n : ℕ) :
    Real.exp (r*doubleLogarithmic n) = Real.log ((n+3:ℕ):ℝ) ^ r := by
  have h : 1 < ((n+3:ℕ):ℝ) := by exact_mod_cast (show 1 < n+3 by omega)
  rw [Real.rpow_def_of_pos (Real.log_pos h),mul_comm]
  rfl

variable {a : ℕ → ℂ} {p : ℝ}

/-- For modulus m^(-p) the absolute convergence domain is the entire plane,
the right half-plane Re s > 1, or the empty set, according to p. -/
theorem doubleLogarithmic_absConvergesAt_iff
    (ha : ∀ n, ‖a n‖ = ((n+3:ℕ):ℝ)^(-p)) (s : ℂ) :
    doubleLogarithmic.AbsConvergesAt a s ↔ 1 < p ∨ p = 1 ∧ 1 < s.re := by
  rw [absConvergesAt_iff,← summable_power_log_iff]
  simp only [ha,exp_doubleLogarithmic]
  exact summable_nat_add_iff (f := fun n : ℕ =>
    (n:ℝ)^(-p) * Real.log (n:ℝ)^(-s.re)) 3

/-- With a decay exponent below one, there is no point of absolute convergence. -/
theorem doubleLogarithmic_absoluteAbscissa_eq_top (hp : p < 1)
    (ha : ∀ n, ‖a n‖ = ((n+3:ℕ):ℝ)^(-p)) :
    doubleLogarithmic.absoluteAbscissa a = ⊤ := by
  rw [absoluteAbscissa_eq_top_iff]
  exact fun s => by simp [doubleLogarithmic_absConvergesAt_iff ha,hp.not_gt,hp.ne]

/-- The critical amplitude 1/m gives absolute abscissa one. -/
theorem doubleLogarithmic_absoluteAbscissa_eq_one
    (ha : ∀ n, ‖a n‖ = ((n+3:ℕ):ℝ)^(-(1:ℝ))) :
    doubleLogarithmic.absoluteAbscissa a = 1 := by
  apply absoluteAbscissa_eq_iff_threshold.mpr
  constructor
  · intro σ hσ
    exact (doubleLogarithmic_absConvergesAt_iff ha _).mpr (.inr ⟨rfl,by exact_mod_cast hσ⟩)
  · intro σ hσ hc
    have h : σ < 1 := by exact_mod_cast hσ
    simp [doubleLogarithmic_absConvergesAt_iff ha, h.not_gt] at hc

/-- Decay faster than 1/m by a fixed positive power gives absolute
convergence at every complex point. -/
theorem doubleLogarithmic_absoluteAbscissa_eq_bot (hp : 1 < p)
    (ha : ∀ n, ‖a n‖ = ((n+3:ℕ):ℝ)^(-p)) :
    doubleLogarithmic.absoluteAbscissa a = ⊥ :=
  absoluteAbscissa_eq_bot_iff.mpr fun s =>
    (doubleLogarithmic_absConvergesAt_iff ha s).mpr (.inl hp)

/-- The upper exponential density of the double logarithms is infinite. -/
theorem doubleLogarithmic_exponentDensity : doubleLogarithmic.exponentDensity = ⊤ := by
  rw [← doubleLogarithmic.absoluteAbscissa_eq_exponentDensity_of_norm_one
    (a := fun _ => 1) (fun _ => norm_one)]
  exact doubleLogarithmic_absoluteAbscissa_eq_top zero_lt_one (fun _ => by simp)

/-- Constant alternating signs give ordered abscissa zero and absolute
abscissa plus infinity. -/
theorem doubleLogarithmic_alternating_abscissae :
    doubleLogarithmic.abscissa (fun n => (-1:ℂ)^n) = 0 ∧
    doubleLogarithmic.absoluteAbscissa (fun n => (-1:ℂ)^n) = ⊤ := by
  simpa only [doubleLogarithmic_exponentDensity] using doubleLogarithmic.alternating_abscissae

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
