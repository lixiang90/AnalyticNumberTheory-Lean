import AnalyticNumberTheory.DirichletSeries.ShiftedPerron
import AnalyticNumberTheory.DirichletSeries.ExponentialSmoothing
import AnalyticNumberTheory.DirichletSeries.LogPerronOrdinary
import AnalyticNumberTheory.DirichletSeries.RieszKernelBounds

/-! # Shifted Mellin inversion for exponential, logarithmic and Riesz means

All three integrals use the same vertical parameter and the same absolute
convergence hypothesis. In particular no room to move the line to the left
is required. The Riesz mean uses the dimensionless weight (1 − n/x)^k/k!.
-/

noncomputable section
open Complex MeasureTheory Finset
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b : ℝ} {k : ℕ}

/-- The function of height obtained from A(s₀+s) x^s K(s) on Re s = b. -/
def shiftedMellinIntegrand (a : ℕ → ℂ) (s₀ : ℂ) (x b : ℝ) (K : ℂ → ℂ) (t : ℝ) : ℂ :=
  let s := (b : ℂ) + t * I
  LSeries a (s₀ + s) * (x : ℂ)^s * K s

/-- A vertical integrable kernel remains integrable after insertion of a
shifted absolutely convergent Dirichlet series and a positive Mellin scale. -/
theorem integrable_shiftedMellinIntegrand (hx : 0 < x) (ha : LSeriesSummable a (s₀+b))
    {K : ℂ → ℂ} (hK : Integrable (fun t : ℝ => K ((b : ℂ)+t*I))) :
    Integrable (shiftedMellinIntegrand a s₀ x b K) := by
  have hc : Continuous (fun t : ℝ => (x : ℂ)^((b : ℂ)+t*I)) :=
    (differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const))
  have hg : Integrable (fun t : ℝ => (x : ℂ)^((b : ℂ)+t*I) * K ((b : ℂ)+t*I)) := by
    apply (hK.norm.const_mul (x^b)).mono' (hc.aestronglyMeasurable.mul hK.aestronglyMeasurable)
    filter_upwards with t
    simp [norm_cpow_eq_rpow_re_of_pos hx]
  have hb := (LSeriesSummable_shift_iff a s₀ b).mpr ha
  have H := (DirichletFrequency.logarithmic.integrable_tendsto_integral_partialSum_mul
    (fun n => LSeries.term a s₀ (n+1))
    ((DirichletFrequency.logarithmic_absConvergesAt _ _).mpr hb) hg).1
  have he (t : ℝ) : DirichletFrequency.logarithmic.sum
      (fun n => LSeries.term a s₀ (n+1)) ((b : ℂ)+t*I) = LSeries a (s₀+((b : ℂ)+t*I)) := by
    have ht : LSeriesSummable (LSeries.term a s₀) ((b : ℂ)+t*I) := hb.of_re_le_re (by simp)
    rw [DirichletFrequency.logarithmic_sum, ht.dirichletSum_eq_LSeries, LSeries_shift]
  unfold shiftedMellinIntegrand
  simpa only [he, mul_assoc] using H

/-- Absolute integrability for the exponential smoothing kernel. -/
theorem integrable_shiftedGamma (hx : 0 < x) (hb : 0 < b) (ha : LSeriesSummable a (s₀+b)) :
    Integrable (shiftedMellinIntegrand a s₀ x b Complex.Gamma) :=
  integrable_shiftedMellinIntegrand hx ha (verticalIntegrable_Gamma hb)

/-- Exponential smoothing on any translated line of absolute convergence. -/
theorem hasSum_shiftedGamma (hx : 0 < x) (hb : 0 < b) (ha : LSeriesSummable a (s₀+b)) :
    HasSum (fun n : ℕ => LSeries.term a s₀ n * (Real.exp (-(n : ℝ)/x) : ℂ))
      ((∫ t, shiftedMellinIntegrand a s₀ x b Complex.Gamma t) / (2*Real.pi)) := by
  have h := hasSum_exponentiallySmoothed (a := a) (F := LSeries a) s₀ hb hx
    (fun t => (ha.of_re_le_re (by simp)).LSeriesHasSum)
  convert h using 1
  unfold gammaSmoothingIntegral
  rw [div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact mul_right_comm _ _ _

/-- Absolute integrability of the positive-order logarithmic smoothing formula. -/
theorem integrable_shiftedPowerLog (hk : 0 < k) (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    Integrable (shiftedMellinIntegrand a s₀ x b (fun s => (s^(k+1))⁻¹)) := by
  apply integrable_shiftedMellinIntegrand hx ha
  have h := integrable_powerLogPerronKernel hk hb 0
  unfold powerLogPerronKernel at h
  simpa using h

/-- The shifted series against the kernel 1/s^(k+1) gives the normalized kth
power of log(x/n) on the coefficient side. -/
theorem shifted_powerLog_perron (hk : 0 < k) (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    powerLogWeightedSum k (LSeries.term a s₀) x =
      (∫ t, shiftedMellinIntegrand a s₀ x b (fun s => (s^(k+1))⁻¹) t) / (2*Real.pi) := by
  simpa only [LSeries_shift, shiftedMellinIntegrand, div_eq_mul_inv] using
    powerLogWeightedSum_eq_perron hk hx hb ((LSeriesSummable_shift_iff a s₀ b).mpr ha)

/-- Riesz means with the scale x^k divided out. -/
def normalizedRieszSum (k : ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * (((1 - n/x : ℝ) : ℂ)^k / k.factorial)

/-- Change of scale between normalized and unnormalized Riesz means. -/
theorem mul_normalizedRieszSum (k : ℕ) (a : ℕ → ℂ) (hx : 0 < x) :
    (x : ℂ)^k * normalizedRieszSum k a x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * (((x - n : ℝ)^k / k.factorial : ℝ) : ℂ) := by
  rw [normalizedRieszSum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm, ← mul_div_assoc, ← mul_pow, ← ofReal_mul, mul_sub, mul_one,
    mul_div_cancel₀ _ hx.ne', ofReal_div, ofReal_pow, ofReal_natCast]

/-- Absolute integrability of the normalized Riesz inversion formula. -/
theorem integrable_shiftedRiesz (hk : 0 < k) (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    Integrable (shiftedMellinIntegrand a s₀ x b (fun s => (rieszDenom k s)⁻¹)) := by
  apply integrable_shiftedMellinIntegrand hx ha
  simpa using integrable_cpow_div_rieszDenom hk (by norm_num : (0 : ℝ) < 1) hb

/-- Shifted Riesz inversion with the dimensionless weight (1 − n/x)^k/k!. -/
theorem shifted_riesz_perron (hk : 0 < k) (hx : 0 < x) (hb : 0 < b)
    (ha : LSeriesSummable a (s₀+b)) :
    normalizedRieszSum k (LSeries.term a s₀) x =
      (∫ t, shiftedMellinIntegrand a s₀ x b (fun s => (rieszDenom k s)⁻¹) t) / (2*Real.pi) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  apply mul_left_cancel₀ (pow_ne_zero k hx')
  rw [mul_normalizedRieszSum _ _ hx,
    ← riesz_perron_formula hk hx hb ((LSeriesSummable_shift_iff a s₀ b).mpr ha),
    ← mul_div_assoc, one_div, ← div_eq_inv_mul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [shiftedMellinIntegrand, LSeries_shift, cpow_add _ _ hx', cpow_natCast, div_eq_mul_inv]
  ring

end AnalyticNumberTheory.DirichletSeries
