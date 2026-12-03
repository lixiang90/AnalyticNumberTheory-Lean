import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileTruncatedIntegrals
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileIntegrals

/-! # The logarithmic moment of the quadratic harmonic kernel at integer cutoffs -/

noncomputable section
open Real Set MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools.Summation

private def cellPrimitive (n : ℕ) (t : ℝ) :=
  (harmonic n : ℝ)*t - (2*(n : ℝ))*log t - ((n : ℝ)*(n+1)/2)*t⁻¹ -
    t*log t + (5/2-eulerMascheroniConstant)*t + 2*log (n.factorial : ℝ)

private theorem primitive_join (n : ℕ) :
    cellPrimitive n (n+1) = cellPrimitive (n+1) (n+1) := by
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hfac : log ((n+1).factorial : ℝ) = log ((n : ℝ)+1) + log (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hp.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  simp only [cellPrimitive, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, hfac]
  field_simp
  ring

private theorem primitive_deriv {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (n : ℝ) (n+1)) :
    HasDerivAt (cellPrimitive n) (quadraticHarmonicProfile t / t) t := by
  have hp : 0 < t := (Nat.cast_nonneg n).trans_lt ht.1
  have hfloor : ⌊t⌋₊ = n := Nat.floor_eq_iff hp.le |>.2 ⟨ht.1.le, ht.2⟩
  have hlog := Real.hasDerivAt_log hp.ne'
  apply (((((((hasDerivAt_id t).const_mul (harmonic n : ℝ)).sub (hlog.const_mul (2*(n : ℝ)))).sub
      ((hasDerivAt_inv hp.ne').const_mul ((n : ℝ)*(n+1)/2))).sub ((hasDerivAt_id t).mul hlog)).add
      ((hasDerivAt_id t).const_mul (5/2-eulerMascheroniConstant))).add_const (2*log (n.factorial : ℝ))).congr_deriv
  simp only [quadraticHarmonicProfile, quadraticHarmonicSum_eq, hfloor, id]
  field_simp
  ring

/-- The signed logarithmic moment of the quadratic profile converges absolutely. -/
theorem integrableOn_log_mul_deriv_quadraticHarmonicProfile :
    IntegrableOn (fun t : ℝ => log t * deriv quadraticHarmonicProfile t) (Ioi 0) :=
  quadraticHarmonicProfile_integrable_moments.2.1.mono'
    (Real.measurable_log.mul (measurable_deriv _)).aestronglyMeasurable
    (ae_of_all _ (fun t => by rw [Real.norm_eq_abs, abs_mul]))

private theorem initial_log_moment :
    (∫ t in (0 : ℝ)..1, log t * deriv quadraticHarmonicProfile t) = -cellPrimitive 1 1 := by
  have hL := (harmonicProfileDifferenceSlope_integrable (Y := 1) zero_lt_one).2
  have hI : IntegrableOn (fun t : ℝ => log t*harmonicProfileDifferenceSlope t) (Ioc 0 1) :=
    hL.mono' (Real.measurable_log.mul measurable_harmonicProfileDifferenceSlope).aestronglyMeasurable
      (ae_of_all _ (fun t => by rw [Real.norm_eq_abs, abs_mul]))
  rw [intervalIntegral.integral_of_le zero_le_one]
  have he : (∫ t in Ioc (0 : ℝ) 1, log t*deriv quadraticHarmonicProfile t) =
      ∫ t in Ioc (0 : ℝ) 1, log t*harmonicProfileDifferenceSlope t + log t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change log t * deriv quadraticHarmonicProfile t = log t * harmonicProfileDifferenceSlope t + log t
    rcases eq_or_lt_of_le ht.2 with rfl | ht'
    · simp
    rw [harmonicProfileDifferenceSlope_of_lt_one ht.1 ht', deriv_quadraticHarmonicProfile_of_lt_one ht.1 ht']
    ring
  rw [he, integral_add hI ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 intervalIntegral.intervalIntegrable_log'),
    integral_log_mul_harmonicProfileDifferenceSlope zero_lt_one, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log, log_one, log_zero]
  norm_num [cellPrimitive, quadraticHarmonicProfile, quadraticHarmonicSum_eq, harmonic_succ]
  <;> ring

private theorem integral_eq_primitive {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in (0 : ℝ)..N, log t * deriv quadraticHarmonicProfile t) =
      log N*quadraticHarmonicProfile N-cellPrimitive N N := by
  induction N, hN using Nat.le_induction with
  | base => simpa using initial_log_moment
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnn : (n : ℝ) ≤ n+1 := by linarith
    have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
        IntervalIntegrable (fun t : ℝ => log t * deriv quadraticHarmonicProfile t) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (integrableOn_log_mul_deriv_quadraticHarmonicProfile.mono_set
        (fun t ht => ha.trans_lt ht.1))
    let G (t : ℝ) := log t*quadraticHarmonicProfile t - cellPrimitive n t
    have hd {t : ℝ} (ht : t ∈ Ioo (n : ℝ) (n+1)) :
        HasDerivAt G (log t*deriv quadraticHarmonicProfile t) t := by
      have h := hp.trans ht.1
      apply (((Real.hasDerivAt_log h.ne').mul
        (hasDerivAt_quadraticHarmonicProfile h).differentiableAt.hasDerivAt).sub (primitive_deriv ht)).congr_deriv
      field_simp
      ring
    have hc : ContinuousOn G (Icc (n : ℝ) (n+1)) := by
      intro t ht
      have h := hp.trans_le ht.1
      apply ContinuousAt.continuousWithinAt
      apply ((Real.continuousAt_log h.ne').mul (hasDerivAt_quadraticHarmonicProfile h).continuousAt).sub
      unfold cellPrimitive
      fun_prop (disch := positivity)
    have HH := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hnn hc (fun t ht => hd ht) (hint hp.le hnn)
    rw [Nat.cast_add, Nat.cast_one, ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hp.le) (hint hp.le hnn),
      ih, HH]
    dsimp only [G]
    rw [primitive_join]
    ring

/-- An exact finite formula for the signed logarithmic moment of the
quadratic profile in terms of H_N and log(N!). -/
theorem integral_log_quadraticHarmonicProfile_nat {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in (0 : ℝ)..N, log t * deriv quadraticHarmonicProfile t) =
      log N*quadraticHarmonicProfile N - ((N : ℝ)*(harmonic N : ℝ)-3*N*log N +
        2*log (N.factorial : ℝ) + (2-eulerMascheroniConstant)*N-1/2) := by
  rw [integral_eq_primitive hN]
  unfold cellPrimitive
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp
  ring

end AnalyticNumberTheory.AnalyticTools.Summation
