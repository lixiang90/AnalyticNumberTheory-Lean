import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileFactorial
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # The signed logarithmic moment of the quadratic harmonic profile -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.Summation

private theorem tendsto_harmonic_first_correction :
    Tendsto (fun N : ℕ => (N : ℝ)*((harmonic N : ℝ)-log N-eulerMascheroniConstant)-1/2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => (1/6 : ℝ)/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have he : (N : ℝ)*((harmonic N : ℝ)-log N-eulerMascheroniConstant)-1/2 =
      (N : ℝ)*((harmonic N : ℝ)-(log N+eulerMascheroniConstant+1/(2*(N : ℝ)))) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (abs_harmonic_sub_log_sub_gamma_sub_half_inv_le hN) hp.le).trans_eq (by field_simp)

private theorem tendsto_log_mul_quadraticHarmonicProfile_sub_one :
    Tendsto (fun N : ℕ => log N*(quadraticHarmonicProfile N-1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => log N/(N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)
  have he : quadraticHarmonicProfile N-1 = (N : ℝ)*quadraticHarmonicRemainder N := by
    dsimp only [quadraticHarmonicProfile, quadraticHarmonicRemainder]
    field_simp
  have hh : |quadraticHarmonicProfile N-1| ≤ 1/(N : ℝ) := by
    rw [he, abs_mul, abs_of_pos hp]
    apply (mul_le_mul_of_nonneg_left (abs_quadraticHarmonicRemainder_le hp) hp.le).trans
    field_simp
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog]
  exact (mul_le_mul_of_nonneg_left hh hlog).trans_eq (by ring)

/-- The signed logarithmic moment of the quadratic profile equals −log(2π).
The finite-cutoff computation reduces it to the ordinary Stirling constant. -/
theorem integral_log_mul_deriv_quadraticHarmonicProfile :
    (∫ t in Ioi 0, log t * deriv quadraticHarmonicProfile t) = -log (2*π) := by
  have hI := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_log_mul_deriv_quadraticHarmonicProfile
    tendsto_natCast_atTop_atTop
  apply tendsto_nhds_unique hI
  have hS := (Real.continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have H := ((tendsto_log_mul_quadraticHarmonicProfile_sub_one.sub tendsto_harmonic_first_correction).sub
    (hS.const_mul 2)).sub_const (log 2)
  rw [show (0 : ℝ)-0-2*log (√π)-log 2 = -log (2*π) by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul two_ne_zero Real.pi_ne_zero]; ring] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [Function.comp_apply]
  rw [integral_log_quadraticHarmonicProfile_nat hN, Stirling.log_stirlingSeq_formula,
    Real.log_mul two_ne_zero hp.ne', Real.log_div hp.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
