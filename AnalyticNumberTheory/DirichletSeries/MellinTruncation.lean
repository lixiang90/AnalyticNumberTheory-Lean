import AnalyticNumberTheory.DirichletSeries.ShiftedSmoothing

/-! # Explicit height errors for shifted Mellin inversion -/

noncomputable section
open Complex MeasureTheory Set
open AnalyticNumberTheory.AnalyticTools

namespace AnalyticNumberTheory.DirichletSeries

variable {a : ℕ → ℂ} {s₀ : ℂ} {x b T M : ℝ} {k : ℕ}

private theorem norm_right_power_tail_le {g : ℝ → ℂ} (hk : 0 < k) (hT : 0 < T)
    (hg : ∀ t : ℝ, t ≠ 0 → ‖g t‖ ≤ M / |t|^(k+1)) :
    ‖∫ t in Ioi T, g t‖ ≤ M / (k * T^k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he : -((k : ℝ)+1) < -1 := by linarith
  calc
    _ ≤ ∫ t : ℝ in Ioi T, M*t^(-((k : ℝ)+1)) := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt he hT).const_mul M)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' := hT.trans ht
      rw [Real.rpow_neg ht'.le, ← Nat.cast_succ, Real.rpow_natCast, ← div_eq_mul_inv]
      simpa only [abs_of_pos ht'] using hg t ht'.ne'
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he hT,
        show -((k : ℝ)+1)+1 = -(k : ℝ) by ring, Real.rpow_neg hT.le, Real.rpow_natCast]
      ring

/-- A power bound away from height zero gives a normalized symmetric tail
bound. No estimate at zero is necessary. -/
theorem norm_mellin_truncation_le {g : ℝ → ℂ} (hk : 0 < k) (hT : 0 < T)
    (hi : Integrable g) (hg : ∀ t : ℝ, t ≠ 0 → ‖g t‖ ≤ M / |t|^(k+1)) :
    ‖(∫ t, g t)/(2*Real.pi) - (∫ t in -T..T, g t)/(2*Real.pi)‖ ≤
      M / (Real.pi*k*T^k) := by
  have hr := norm_right_power_tail_le hk hT hg
  have hl := norm_right_power_tail_le (g := fun t => g (-t)) (M := M) hk hT
    (fun t ht => by simpa only [abs_neg] using hg (-t) (neg_ne_zero.mpr ht))
  rw [integral_comp_neg_Ioi] at hl
  have htotal := intervalIntegral.integral_Iic_add_Ioi (b := -T) hi.integrableOn hi.integrableOn
  have hmid := intervalIntegral.integral_interval_add_Ioi (a := -T) (b := T)
    hi.integrableOn hi.integrableOn
  have hp : ‖(2*Real.pi : ℂ)‖ = 2*Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [← sub_div, norm_div, hp, ← htotal, ← hmid,
    show ∀ l m r : ℂ, l+(m+r)-m=l+r by intros; abel]
  exact (div_le_div_of_nonneg_right ((norm_add_le ..).trans (add_le_add hl hr))
    (by positivity)).trans_eq (by ring)

/-- Translate any power majorant for the Mellin kernel into an explicit
height error involving the absolute mass on the chosen line. -/
theorem norm_shiftedMellin_truncation_le (hk : 0 < k) (hx : 0 < x) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) {K : ℂ → ℂ}
    (hi : Integrable (shiftedMellinIntegrand a s₀ x b K))
    (hK : ∀ t : ℝ, t ≠ 0 → ‖K ((b : ℂ)+t*I)‖ ≤ M / |t|^(k+1)) :
    ‖(∫ t, shiftedMellinIntegrand a s₀ x b K t)/(2*Real.pi) -
      (∫ t in -T..T, shiftedMellinIntegrand a s₀ x b K t)/(2*Real.pi)‖ ≤
      (∑' n, ‖LSeries.term a (s₀+b) n‖) * x^b * M / (Real.pi*k*T^k) := by
  apply norm_mellin_truncation_le hk hT hi
  intro t ht
  have hL : ‖LSeries a (s₀+((b : ℂ)+t*I))‖ ≤ ∑' n, ‖LSeries.term a (s₀+b) n‖ := by
    have hs : LSeriesSummable a (s₀+((b : ℂ)+t*I)) := ha.of_re_le_re (by simp)
    apply (norm_tsum_le_tsum_norm hs.norm).trans_eq
    exact tsum_congr fun n => by simp [LSeries.norm_term_eq]
  simp only [shiftedMellinIntegrand, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  rw [show ((b : ℂ)+t*I).re = b by simp, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hx.le _)) (hK t ht)
    (norm_nonneg _) (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (Real.rpow_nonneg hx.le _))

/-- The Riesz denominator is the finite product in the iterated Gamma recurrence. -/
theorem rieszDenom_mul_Gamma (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    rieszDenom k s * Complex.Gamma s = Complex.Gamma (s + (↑(k+1 : ℕ) : ℂ)) := by
  have hn (j : ℕ) : s + (j : ℂ) ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold rieszDenom
  induction k with
  | zero =>
    have hne : s ≠ 0 := by simpa using hn 0
    simp [Complex.Gamma_add_one _ hne]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_succ (k+1), ← add_assoc,
      Complex.Gamma_add_one _ (hn _), mul_comm]

/-- A completely explicit Gamma majorant at any nonzero height. -/
theorem norm_Gamma_le_riesz_power (k : ℕ) {s : ℂ} (hs : 0 < s.re) (ht : s.im ≠ 0) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma (s.re + k + 1) / |s.im|^(k+1) := by
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr ht) _)).mpr
  have hp : 0 < (s + (↑(k+1 : ℕ) : ℂ)).re := by simp; positivity
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (im_pow_le_rieszDenom_norm k s) (norm_nonneg _)).trans ?_
  rw [← norm_mul, rieszDenom_mul_Gamma k hs]
  simpa [add_assoc] using norm_Gamma_le_real hp

/-- The error of exponential smoothing at height T has an explicit bound
for every positive integral decay exponent k. -/
theorem shiftedGamma_truncation_le (hk : 0 < k) (hx : 0 < x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) :
    ‖(∑' n : ℕ, LSeries.term a s₀ n * (Real.exp (-(n : ℝ)/x) : ℂ)) -
      (∫ t in -T..T, shiftedMellinIntegrand a s₀ x b Complex.Gamma t)/(2*Real.pi)‖ ≤
      (∑' n, ‖LSeries.term a (s₀+b) n‖) * x^b * Real.Gamma (b+k+1) / (Real.pi*k*T^k) := by
  rw [(hasSum_shiftedGamma hx hb ha).tsum_eq]
  apply norm_shiftedMellin_truncation_le hk hx hT ha (integrable_shiftedGamma hx hb ha)
  intro t ht
  simpa using norm_Gamma_le_riesz_power k (s := (b : ℂ)+t*I) (by simpa) (by simpa)

/-- Logarithmic smoothing of order k costs at most B x^b/(π k T^k) in
absolute value when truncated at height T. -/
theorem shiftedPowerLog_truncation_le (hk : 0 < k) (hx : 0 < x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) :
    ‖powerLogWeightedSum k (LSeries.term a s₀) x -
      (∫ t in -T..T, shiftedMellinIntegrand a s₀ x b (fun s => (s^(k+1))⁻¹) t)/(2*Real.pi)‖ ≤
      (∑' n, ‖LSeries.term a (s₀+b) n‖) * x^b / (Real.pi*k*T^k) := by
  rw [shifted_powerLog_perron hk hx hb ha]
  suffices H : ∀ t : ℝ, t ≠ 0 → ‖(((b : ℂ)+t*I)^(k+1))⁻¹‖ ≤ 1 / |t|^(k+1) by
    simpa only [mul_one] using norm_shiftedMellin_truncation_le hk hx hT ha
      (integrable_shiftedPowerLog hk hx hb ha) H
  intro t ht
  rw [norm_inv, norm_pow, one_div]
  apply inv_anti₀ (pow_pos (abs_pos.mpr ht) _)
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using abs_im_le_norm ((b : ℂ)+t*I)) _

/-- Normalized Riesz smoothing of order k has the same bound as its
logarithmic counterpart, with no additional power of the cutoff. -/
theorem shiftedRiesz_truncation_le (hk : 0 < k) (hx : 0 < x) (hb : 0 < b) (hT : 0 < T)
    (ha : LSeriesSummable a (s₀+b)) :
    ‖normalizedRieszSum k (LSeries.term a s₀) x -
      (∫ t in -T..T, shiftedMellinIntegrand a s₀ x b (fun s => (rieszDenom k s)⁻¹) t)/(2*Real.pi)‖ ≤
      (∑' n, ‖LSeries.term a (s₀+b) n‖) * x^b / (Real.pi*k*T^k) := by
  rw [shifted_riesz_perron hk hx hb ha]
  suffices H : ∀ t : ℝ, t ≠ 0 → ‖(rieszDenom k ((b : ℂ)+t*I))⁻¹‖ ≤ 1 / |t|^(k+1) by
    simpa only [mul_one] using norm_shiftedMellin_truncation_le hk hx hT ha
      (integrable_shiftedRiesz hk hx hb ha) H
  intro t ht
  rw [norm_inv, one_div]
  exact inv_anti₀ (pow_pos (abs_pos.mpr ht) _)
    (by simpa using im_pow_le_rieszDenom_norm k ((b : ℂ)+t*I))

end AnalyticNumberTheory.DirichletSeries
