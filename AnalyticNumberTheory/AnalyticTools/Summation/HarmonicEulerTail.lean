import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerMaclaurin

/-! # The all-orders expansion of harmonic numbers and Euler's constant -/

noncomputable section
open Finset MeasureTheory Filter
open scoped Nat Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

/-- Every correction in the finite inverse-power expansion tends to zero. -/
theorem tendsto_harmonicEulerCorrection (m : ℕ) :
    Tendsto (harmonicEulerCorrection m) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 1/(2*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have h₂ : Tendsto (fun x : ℝ => ∑ j ∈ Ico 1 m,
      bernoulliKernel (2*j) 0 * (2*j-1)! / x^(2*j)) atTop (𝓝 (∑ _j ∈ Ico 1 m, (0:ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    have hj' := (mem_Ico.mp hj).1
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : 2*j ≠ 0))
  unfold harmonicEulerCorrection
  simpa only [sum_const_zero,sub_zero] using h₁.sub h₂

/-- Absolute convergence of the tail integral and a computable bound.
The factor of two comes from bounding the two Bernoulli values separately. -/
theorem harmonicEulerDensity_tail {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (harmonicEulerDensity m) (Set.Ioi x) ∧
    |∫ t in Set.Ioi x, harmonicEulerDensity m t| ≤
      (2*m)! * (2 * |bernoulliKernel (2*m) 0|) / ((2*m:ℝ) * x^(2*m)) := by
  let C : ℝ := (2*m)! * (2 * |bernoulliKernel (2*m) 0|)
  let p : ℝ := -((2*m+1:ℕ):ℝ)
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : p < -1 := by dsimp [p]; push_cast; linarith
  have hi : IntegrableOn (fun t : ℝ => C * t^p) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt hp hx).const_mul C
  have hb (t : ℝ) (ht : t ∈ Set.Ioi x) : ‖harmonicEulerDensity m t‖ ≤ C * t^p := by
    have ht₀ : 0 < t := hx.trans ht
    rw [harmonicEulerDensity,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (pow_pos ht₀ _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [C,p]
    rw [Real.rpow_neg ht₀.le,Real.rpow_natCast,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (abs_sub _ _).trans (by linarith [abs_bernoulliKernel_even_le hm t])
  have hBK : Measurable (bernoulliKernel (2*m)) :=
    ((continuous_bernoulliFun _).measurable.comp measurable_fract).div_const _
  have hD : IntegrableOn (harmonicEulerDensity m) (Set.Ioi x) := by
    refine hi.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono hb)
    exact (show Measurable (harmonicEulerDensity m) by
      unfold harmonicEulerDensity
      fun_prop).aestronglyMeasurable
  refine ⟨hD,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on hD.norm hi measurableSet_Ioi hb).trans (le_of_eq ?_)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hp hx]
  have he : p+1 = -((2*m:ℕ):ℝ) := by dsimp [p]; push_cast; ring
  rw [he,Real.rpow_neg hx.le,Real.rpow_natCast]
  unfold C
  push_cast
  field_simp

/-- Exact Euler–Maclaurin expansion of H_N at every positive order m.
The last integral is the signed remainder after the term N^(2−2m). -/
theorem harmonic_euler_expansion {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (harmonic N:ℝ) = Real.log N + Real.eulerMascheroniConstant + harmonicEulerCorrection m N -
      ∫ t in Set.Ioi (N:ℝ), harmonicEulerDensity m t := by
  have h₁ := Real.tendsto_harmonic_sub_log.sub
    ((tendsto_harmonicEulerCorrection m).comp tendsto_natCast_atTop_atTop)
  have h₂ := intervalIntegral_tendsto_integral_Ioi (N:ℝ)
    (harmonicEulerDensity_tail hm (by exact_mod_cast hN : 0 < (N:ℝ))).1
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have h := tendsto_nhds_unique_of_eventuallyEq
    (h₁.sub_const ((harmonic N:ℝ)-Real.log N-harmonicEulerCorrection m N)) h₂
    ((eventually_ge_atTop N).mono fun n hn => harmonic_euler_difference hN hn hm)
  linarith only [h]

/-- A rigorous finite approximation to Euler's constant from H_N and
the first m−1 even corrections. -/
theorem abs_eulerMascheroniConstant_sub_harmonic_approx {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    |Real.eulerMascheroniConstant -
      ((harmonic N:ℝ) - Real.log N - harmonicEulerCorrection m N)| ≤
      (2*m)! * (2 * |bernoulliKernel (2*m) 0|) / ((2*m:ℝ) * (N:ℝ)^(2*m)) := by
  rw [harmonic_euler_expansion hN hm]
  convert (harmonicEulerDensity_tail hm (by exact_mod_cast hN : 0 < (N:ℝ))).2 using 2
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
