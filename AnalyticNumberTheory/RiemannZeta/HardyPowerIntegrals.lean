import AnalyticNumberTheory.AnalyticTools.Summation.MonotoneIntegralWeights
import AnalyticNumberTheory.AnalyticTools.WeightedExponentialIntegrals
import AnalyticNumberTheory.RiemannZeta.AbsoluteFirstMoment
import AnalyticNumberTheory.RiemannZeta.HardyOscillation

/-! # Power-weighted Hardy waves against absolutely convergent zeta series -/

noncomputable section

open Complex Real Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.RiemannZeta

/-- The elementary Hardy phase multiplied by a real power of the height. -/
def hardyPowerWave (p t : ℝ) : ℂ :=
  ((t ^ p : ℝ) : ℂ) * Complex.exp ((hardyPhase t : ℂ) * I)

/-- Continuity of the power-weighted wave at positive heights. -/
theorem continuousAt_hardyPowerWave (p : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (hardyPowerWave p) t := by
  unfold hardyPowerWave hardyPhase
  fun_prop (disch := positivity)

/-- Uniform oscillatory integral bound at each logarithmic frequency, with
an increasing power weight and arbitrary stationary point. -/
theorem norm_integral_hardyPowerWave_mode (n : ℕ) {p T : ℝ} (hp : 0 ≤ p) (hT : 0 < T) :
    ‖∫ t : ℝ in T..(2 * T), hardyPowerWave p t * Complex.exp (((-Real.log n * t : ℝ) : ℂ) * I)‖ ≤
      48 * (2 * T) ^ p * Real.sqrt T := by
  let f (t : ℝ) := Complex.exp (((hardyPhase t - t * Real.log n : ℝ) : ℂ) * I)
  have hab : T ≤ 2 * T := by linarith
  have hpos {x : ℝ} (hx : x ∈ Icc T (2 * T)) := hT.trans_le hx.1
  have hf (x : ℝ) (hx : x ∈ Icc T (2 * T)) : ContinuousAt f x := by
    have := hpos hx
    dsimp only [f, hardyPhase]
    fun_prop (disch := positivity)
  have hfm : StronglyMeasurable f := by dsimp [f, hardyPhase]; fun_prop
  have H := norm_integral_monotone_weight hab f (fun t => t ^ p) (fun t => p * t ^ (p - 1))
    hf hfm (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hpos ht).ne'))
    (fun t ht => ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hpos ht).ne')).const_mul p).continuousAt.continuousWithinAt)
    (Or.inr fun t ht => mul_nonneg hp (Real.rpow_nonneg (hpos ht).le _))
    (fun t ht => by rw [abs_of_nonneg (Real.rpow_nonneg (hpos ht).le _)]; exact Real.rpow_le_rpow (hpos ht).le ht.2 hp)
    (fun _ ht => norm_integral_hardyPhase_sub_log_on_subinterval n hT ht)
  have he (t : ℝ) : hardyPowerWave p t * Complex.exp (((-Real.log n * t : ℝ) : ℂ) * I) =
      ((t ^ p : ℝ) : ℂ) * f t := by
    dsimp only [hardyPowerWave, f]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [he]
  exact H.trans_eq (by ring)

/-- On a fixed line σ>1, the power-weighted Hardy wave against zeta has
dyadic integral O(T^(p+1/2)) for every p≥0. -/
theorem norm_integral_hardyPowerWave_zeta {σ p : ℝ} (hσ : 1 < σ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T →
      ‖∫ t : ℝ in T..(2 * T), hardyPowerWave p t * riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * T ^ (p + 1 / 2) := by
  let c (n : ℕ) : ℂ := (((n : ℝ) + 2) ^ (-σ) : ℝ)
  let ω (n : ℕ) := -Real.log ((n : ℝ) + 2)
  have hc : Summable (fun n => ‖c n‖) := by
    have he (n : ℕ) : ‖c n‖ = ((n : ℝ) + 2) ^ (-σ) := by
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [he]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith))
  let S := ∑' n, ‖c n‖
  have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨48 * 2 ^ p * (1 + S), by positivity, fun {T} hT => ?_⟩
  have hab : T ≤ 2 * T := by linarith
  have hw : ContinuousOn (hardyPowerWave p) (Icc T (2 * T)) :=
    fun t ht => (continuousAt_hardyPowerWave p (hT.trans_le ht.1)).continuousWithinAt
  have hz : ContinuousOn (fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I)) (Icc T (2 * T)) := by
    intro t _
    apply ContinuousAt.continuousWithinAt
    apply (differentiableAt_riemannZeta ?_).continuousAt.comp
      (show ContinuousAt (fun x : ℝ => (σ : ℂ) + (x : ℂ) * I) t by fun_prop)
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have hexp : exponentialSeries c ω = fun t : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * I) - 1 :=
    funext fun t => (riemannZeta_sub_one_eq_exponentialSeries hσ t).symm
  have hmode (n : ℕ) :
      ‖∫ t : ℝ in T..(2 * T), hardyPowerWave p t * Complex.exp (((ω n * t : ℝ) : ℂ) * I)‖ ≤
        48 * (2 * T) ^ p * Real.sqrt T := by
    simpa only [ω, Nat.cast_add, Nat.cast_ofNat] using norm_integral_hardyPowerWave_mode (n + 2) hp hT
  have hsum := norm_integral_weighted_exponentialSeries_le c ω hc (hw.intervalIntegrable_of_Icc hab) hmode
  have hone := norm_integral_hardyPowerWave_mode 1 hp hT
  simp only [Nat.cast_one, Real.log_one, neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hone
  have he (t : ℝ) : hardyPowerWave p t * riemannZeta ((σ : ℂ) + (t : ℂ) * I) =
      hardyPowerWave p t + hardyPowerWave p t * exponentialSeries c ω t := by rw [hexp]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (hw.intervalIntegrable_of_Icc hab)
    (by rw [hexp]; exact (hw.mul (hz.sub continuousOn_const)).intervalIntegrable_of_Icc hab)]
  apply (norm_add_le ..).trans ((add_le_add hone hsum).trans_eq ?_)
  dsimp only [S]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le, Real.sqrt_eq_rpow, Real.rpow_add hT p (1 / 2)]
  ring

end AnalyticNumberTheory.RiemannZeta
